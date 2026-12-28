# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 30 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and in the definitions (`Grip.v`, and `Visitor.v` in the folder of result XXIII):

| Change | Rejected in |
|---|---|
| The attraction decreases like 1/d^3 instead of 1/d^2 | `Once.v` |
| The visitor may leave the axis of symmetry | `Once.v` |
| The potential forgets the attraction between the visitor and one of the twins | `Loosens.v` |
| The grip loosens by one per cent at least | `Loosens.v` |
| The visitor may have no mass | `Loosens.v` |
| The pair may finish on any orbit | `Loosens.v` |
| The visitor may stay near the pair in the end | `Loosens.v` |
| Nothing is lost at all (the fraction eps may be zero) | `Slightly.v` |
| Almost nothing is lost, whatever the energy | `Slightly.v` |
| Almost nothing is lost, whatever the mass of the visitor | `Slightly.v` |
| The energy is the energy of the pair alone | `Slightly.v` |
| The threshold is reached | `Slightly.v` |
| The threshold is 99 per cent | `Slightly.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| The quantity which decides has the wrong sign | `Serrage.v` |
| At the first passage, L w is 17+4m instead of 16+4m | `Arrivee.v` |
| At the first passage, L^2 is 12+5r instead of 11+5r | `Arrivee.v` |
| The pair closes at all times, even after the first passage | `Arrivee.v` |
| The loss near the pair is 3 per cent smaller | `Ineg.v` |
| The final comparison: the loss near the pair is 3 instead of 2.1 | `Ineg.v` |
| The final comparison: no time is needed to reach x = sqrt 3 | `Ineg.v` |
| The final comparison: the pair does not get tighter while the visitor leaves | `Ineg.v` |
| The pair makes less than a quarter of a turn before the stop | `Sortie.v` |
| The pair gets tighter twice as fast | `Sortie.v` |
| The size of the trio may grow a little on the way out | `Sortie.v` |
| The potential may go one per cent below its value for the pair alone | `Etreinte.v` |
| The pair stays closer than a radius 30 (instead of 40) | `Lent.v` |
| A little energy is left at infinity, and the visitor still falls back | `Zero.v` |
| A visitor is stopped even if it is fast | `Capture0.v` |
| A slow visitor is stopped even if it has almost no mass | `Capture0.v` |
| The energy left to the pair may be twice as large | `Slightly.v` |
