"""Build the journal manuscript and its supplementary archive from this checkout."""
from pathlib import Path
import argparse
import shutil
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parent
output = root / 'build'
code = ['check.py', 'TransportColour.lean', 'RecorderComplexity.lean']
manuscript = ['main.tex', 'abstract.tex', 'body.tex', 'refs.bib', 'sn-jnl.cls', 'sn-basic.bst', *code]

def archive(name, files):
    with ZipFile(output / name, 'w') as target:
        for destination, source in sorted(files.items()):
            entry = ZipInfo(destination, (2026, 12, 7, 0, 0, 0))
            entry.compress_type = ZIP_DEFLATED
            entry.external_attr = 0o100644 << 16
            target.writestr(entry, (root / source).read_bytes())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('pdfs', 'archives'))
    action = parser.parse_args().action
    output.mkdir(exist_ok=True)
    if action == 'pdfs':
        directory = output / 'historical-inference'
        directory.mkdir(exist_ok=True)
        for name in manuscript:
            shutil.copyfile(root / name, directory / name)
        latex = ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex']
        for cmd in [latex, ['bibtex', 'main'], latex, latex]:
            subprocess.run(cmd, cwd=directory, check=True, stdout=subprocess.DEVNULL)
        shutil.copyfile(directory / 'main.pdf', output / 'historical-inference.pdf')
    else:
        archive('manuscript-source.zip', {name: name for name in manuscript})
        archive('ESM_1.zip', {**dict(zip(code, code)), 'README.txt': 'README-supplement.txt'})

if __name__ == '__main__':
    main()
