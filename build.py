"""Build the two paper editions and their source archives from this checkout."""
from pathlib import Path
import argparse
import shutil
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parent
output = root / 'build'
code = ['check.py', 'TransportColour.lean', 'RecorderComplexity.lean']
shared = ['abstract.tex', 'body.tex', 'refs.bib', *code]
editions = {
    'historical-inference': {'main.tex': 'main.tex', 'sn-jnl.cls': 'sn-jnl.cls', 'sn-basic.bst': 'sn-basic.bst'},
    'house-edition': {'main.tex': 'house.tex'},
}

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
    for name, front in editions.items():
        files = {**dict(zip(shared, shared)), **front}
        if action == 'archives':
            archive('manuscript-source.zip' if name == 'historical-inference' else 'house-overleaf.zip', files)
        else:
            directory = output / name
            directory.mkdir(exist_ok=True)
            for dest, source in files.items():
                shutil.copyfile(root / source, directory / dest)
            latex = ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', 'main.tex']
            for cmd in [latex, ['bibtex', 'main'], latex, latex]:
                subprocess.run(cmd, cwd=directory, check=True, stdout=subprocess.DEVNULL)
            shutil.copyfile(directory / 'main.pdf', output / (name + '.pdf'))
    if action == 'archives':
        archive('ESM_1.zip', {**dict(zip(code, code)), 'README.txt': 'README-supplement.txt'})

if __name__ == '__main__':
    main()
