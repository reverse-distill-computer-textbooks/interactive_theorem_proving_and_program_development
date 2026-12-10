# Interactive Theorem Proving and Program Development: Coq’Art study guide

Independent companion to Yves Bertot and Pierre Castéran’s [Springer edition](https://link.springer.com/book/10.1007/978-3-662-07964-5) (2004, ISBN 9783540208549). The 16 chapters, 311 numbered sections and subsections, and insertion-sort appendix follow the [author-hosted contents](https://www.labri.fr/perso/casteran/CoqArt/coqart-toc.pdf). Topic labels may be editorial; IDs, nesting, and sequence are preserved. The book’s prose, proofs, figures, and exercises are not reproduced.

## Read

Serve the repository root with `python3 -m http.server 8000 --bind 127.0.0.1` and open [the local reader](http://127.0.0.1:8000/). It includes chapter and section navigation, full-text search, and code previews. Markdown, sanitization, and highlight libraries load from version-pinned CDNs. Alternatively, read the [Markdown introduction](start.md) and [chapter manifest](chapters.json).

## Run the lab

```sh
rocq compile examples/Select.v
python3 -m unittest discover -s tests -v
python3 examples/select_readings.py
rustc --edition=2021 --test examples/select_readings.rs -o /tmp/coqart-select-tests
/tmp/coqart-select-tests
rustc --edition=2021 examples/select_readings.rs -o /tmp/coqart-select
/tmp/coqart-select
```

The modern Rocq 9.2 proof checks two axiom-free theorems and a concrete example. It is not a port of the textbook’s 2004 examples. The Python and Rust demos both print `7 5 9 5`; their tests cover all 3,280 lists of length 0–7 over three boundary values and every split, plus a direct order-and-duplicates fixture. The [authors’ companion page](https://www.labri.fr/perso/casteran/CoqArt/) links historical materials; the [community code repository](https://github.com/rocq-community/coq-art) maintains the book’s examples separately.

The [MIT license](LICENSE) applies only to this repository’s original files.
