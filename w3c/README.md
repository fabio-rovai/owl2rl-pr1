# Pinned W3C tables

This folder contains the two W3C Recommendations that the proof is checked against, OWL 2 Direct Semantics and OWL 2 Profiles. The files were fetched on 20 Dec 2026 and have not been edited. The `specs/MANIFEST.json` file contains the sha256 for each file.

The `cells/` folder contains one JSON record for each table cell. The `check.py` script checks the hashes, re-extracts the cells, and compares every Lean docstring with its cell byte for byte.

```
python3 w3c/check.py --doc ds --lean --module OwlRlPr1.Full.Pinned.DirectSemantics --project .
python3 w3c/check.py --doc profiles --lean --module OwlRlPr1.Full.Pinned.Rules --project .
```

The two HTML files are copyright W3C and are copied in their original form under the W3C document use rules (https://www.w3.org/Consortium/Legal/copyright-documents). The copyright notice and status are left intact in each file. The rest of the folder is covered by the MIT licence of this repository. The original files are at https://www.w3.org/TR/owl2-direct-semantics/ and https://www.w3.org/TR/owl2-profiles/.

The `owl2-tests/` folder contains the 40 OWL 2 RL tests from the W3C OWL 2 test cases archive (https://www.w3.org/2009/11/owl-test/). The tests have both a functional-syntax and an RDF/XML premise. This data was extracted from the archive using the `extract_rl.py` script.

`PROVENANCE.json` lists every source file with its URL and sha256. `rl/dropped.json` lists the 50 RL tests that were left out, with the forms each one has.
