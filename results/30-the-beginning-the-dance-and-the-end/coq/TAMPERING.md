# Altered versions, all rejected

To test the proof, we changed it on purpose and compiled it again, with everything that depends on the change. Coq rejected the 24 versions below. The unchanged version, compiled in the same way, was accepted.

Changes in the statements and in their definitions (`BeginningDanceEnd.v`):

| Change | Rejected in |
|---|---|
| The star which comes and the star which leaves are exchanged | `BeginningDanceEnd.v` |
| The alignments are exactly the list u, without erasing anything | `BeginningDanceEnd.v` |
| The star which comes was even farther away | `BeginningDanceEnd.v` |
| The two other stars are twice as close to each other as they are | `BeginningDanceEnd.v` |
| The energy is -2 | `BeginningDanceEnd.v` |
| The list u may use any numbers as letters | `BeginningDanceEnd.v` |
| The endless dance follows u without any tail | `BeginningDanceEnd.v` |
| The fixed tail has 134 letters | `BeginningDanceEnd.v` |
| The captured star was at a bounded distance before, too | `BeginningDanceEnd.v` |
| The star leaves before the endless dance is over | `BeginningDanceEnd.v` |
| Backwards in time, the velocities keep their signs | `BeginningDanceEnd.v` |

Changes in the proof:

| Change | Rejected in |
|---|---|
| The escape criterion is asked for the first state itself, not for this state seen backwards in time | `Deux32.v` |
| The arrival is not seen backwards in time | `Deux32.v` |
| The chain may begin with any box | `Chaine32.v` |
| The wrong star is far away | `Chaine32.v` |
| The first alignment is forgotten | `Mouv32.v` |
| The way in is the way out, not reversed | `Mots32.v` |
| The way in is reversed, but its two ends are not exchanged | `Mots32.v` |
| The letters of the way in are not erased | `Mots32.v` |
| The parity of the number of loops is wrong | `Mots32.v` |
| The names of the stars are not exchanged in the right way | `Trajet32.v` |
| The way out comes before the dance | `Trajet32.v` |
| The durations of the flights may be zero | `Sansfin32.v` |
| The endless motion is bounded by the bound of its late part only | `Sansfin32.v` |
