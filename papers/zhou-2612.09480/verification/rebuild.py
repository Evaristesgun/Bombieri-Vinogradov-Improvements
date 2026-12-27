#!/usr/bin/env python3
"""Check the contents of the upload, build in a temporary directory and inspect the PDF.

From a copy of the complete archive, run python3 verification/rebuild.py.
Needs pdfLaTeX and Poppler's pdfinfo, pdffonts and pdftotext on PATH.
The output files in verification/ are left intact. Use --export DIR to
write a new build and logs to an empty directory.
"""
import argparse, hashlib, re, subprocess, tempfile, zipfile
from pathlib import Path
from datetime import datetime, timezone
from shutil import copyfile
from sys import version

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(root, out):
    path = root/"Hexagon-Source.zip"
    with zipfile.ZipFile(path) as z:
        require(z.namelist()==["main.tex"] and z.testzip() is None,"ZIP inventory or CRC")
        data = z.read("main.tex")
    require(data == (root/"source/main.tex").read_bytes(),"source mismatch")
    src = data.decode("utf-8")
    title = "Third-order uniformity and primes in a fixed residue class"
    author = "William Zhou"
    require(re.findall(r"\\author\{([^}]+)\}",src)==[author],"author")
    require(not re.search(r"\\(?:include|input|includegraphics|write18|bibliography)\b",src),
            "unexpected input")
    labels = re.findall(r"\\label\{([^}]+)\}",src)
    refs = set(re.findall(r"\\(?:ref|eqref|pageref)\{([^}]+)\}",src))
    bib = re.findall(r"\\bibitem\{([^}]+)\}",src)
    cited = {k.strip() for c in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}",src)
             for k in c.split(",")}
    require(len(labels)==len(set(labels)) and refs<=set(labels),"cross references")
    require(len(bib)==len(set(bib)) and set(bib)==cited,"bibliography keys")
    print("UTC", datetime.now(timezone.utc).isoformat(timespec="seconds"))
    print("Python",version.split()[0])
    print("ZIP member: main.tex (only), byte-identical to source/main.tex")
    print("ZIP bytes:",path.stat().st_size," Expanded bytes:",len(data))
    require(path.stat().st_size<=100*2**20 and path.stat().st_size+len(data)<=250*2**20,
            "archive limits")
    print("ZIP SHA256:",sha(path.read_bytes()))
    print("TeX SHA256:",sha(data))
    print(f"Labels: {len(labels)} unique, {len(refs)} distinct keys used, none missing.")
    print(f"Bibliography: {len(bib)} entries. Every citation resolves and every entry is cited.")
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        (tmp/"main.tex").write_bytes(data)
        args = ["pdflatex","-no-shell-escape","-interaction=nonstopmode",
                "-halt-on-error","-file-line-error","main.tex"]
        print("Fresh directory, command:",*args)
        state = None
        for i in range(1,4):
            p = subprocess.run(args,cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(p.returncode==0,p.stdout[-1500:].decode(errors="replace"))
            current = [(tmp/("main."+s)).read_bytes() for s in ("aux","toc","out")]
            print("Pass",i,"exit",p.returncode,"stable aux/toc/out:",state==current if state else "initial")
            if i==3:
                require(current==state,"unstable references")
            state = current
        log = (tmp/"main.log").read_text(errors="replace")
        print(log.splitlines()[0])
        diag = [s for s in log.splitlines() if re.search(
            r"Overfull|Underfull|Warning|Missing character|undefined references|^!|multiply defined|LaTeX Error",s)]
        require(not diag,diag)
        print("Final log: no warnings, overfull or underfull boxes, missing glyphs or unresolved references.")
        def tool(cmd):
            return subprocess.check_output(cmd,cwd=tmp).decode("utf-8",errors="replace")
        info = tool(["pdfinfo","main.pdf"])
        meta = dict((x.split(":",1)[0],x.split(":",1)[1].strip()) for x in info.splitlines() if ":" in x)
        require(meta["Title"]==title and meta["Author"]==author,"PDF metadata")
        for key in ("Title","Author","Pages","Page size","Producer","JavaScript","Encrypted"):
            print(key,meta[key],sep=": ")
        raw = tool(["pdftotext","-layout","main.pdf","-"])
        pages = [s for s in raw.split("\f") if s.strip()]
        require(len(pages)==int(meta["Pages"]) and all(len(s.strip())>150 for s in pages),"empty pages")
        require("??" not in raw and author.upper() in pages[0] and "AI declaration" in pages[-1],"text")
        fonts = tool(["pdffonts","main.pdf"])
        rows = fonts.splitlines()[2:]
        require(rows and all(r.split()[-5]=="yes" for r in rows),"font embedding")
        print("Embedded fonts:",len(rows),"of",len(rows))
        print("PDF SHA256:",sha((tmp/"main.pdf").read_bytes()))
        print("PASS | Source, compilation, references and PDF checks only.")
        if out:
            out.mkdir(parents=True,exist_ok=True)
            require(not list(out.iterdir()),"export directory must be empty")
            for a,b in [("main.pdf","William-Zhou-Fixed-Class.pdf"),("main.log","pdflatex.log")]:
                copyfile(tmp/a,out/b)
            (out/"fonts.txt").write_text(fonts)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--export",type=Path)
    args=ap.parse_args()
    run(Path(__file__).resolve().parent.parent,args.export)
