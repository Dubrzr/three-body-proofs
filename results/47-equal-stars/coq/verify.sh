#!/bin/bash
# The whole verification of result XLVII by Coq, on one computer. With four processors : about one hour without the searches, two hours more for six bodies, and about three days for seven bodies.
# On GitHub the searches are shared between twenty computers (.github/workflows/coq-xlvii.yml).
# The definitions are in Words.v, the theorems in Statement47.v. Needed : Coq 8.18, Coquelicot, Interval, and Mathematical Components (algebra, real-closed, analysis, algebra-tactics).
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:-$(mktemp -d)}"; echo "folder : $W"
bash "$H/compile.sh" "$W" && bash "$H/altered.sh" "$W" && bash "$H/search.sh" 6 "$W" && bash "$H/search.sh" 7 "$W" && bash "$H/end.sh" "$W"
