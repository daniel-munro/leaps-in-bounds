# Arrangements of lines in general position

## Generators

- **Rare types are what's hard.** Random draws of small coefficients found 32000 of the 38609 types of 8 lines in about a minute, and then new ones got rare. Deleting a random line from an arrangement found and adding one back in every cell of its dual arrangement found the last types slowly too. Marking each line in turn as the line at infinity, by a projective map, is far better at filling them in.
- For 9 lines, one level of that from every extension of the 8-line types missed 996 of the 3111341 types. They're 100 complete projective classes, so changing the marked line in anything already found can't reach them. They came from Christ's catalogue (`christ-2011`), with integer coordinates found by linear programming.
- In random draws, redraw a line that's parallel to an earlier one rather than rejecting the whole arrangement: rejecting made the generator for 12 lines about 25 times slower.
- Repeats matter less with more lines: 100 million random draws gave 96464831 types for 11 lines and 99940481 for 12, but 136.5 million draws gave only 56.8 million for 10. What limits those witnesses is the time to print and check them, 35 to 40 minutes per 100 million. A few draws in 100 million have three lines through a point and have to be left out.

## Ceilings

A witness can't have more arrangements than there are types. Counting from the published order types of points gives, with mirror images identified (one contributor's calculation):

| Affine lines | Straight lines | Pseudolines |
|---:|---:|---:|
| 8 | 38,609 | 38,612 |
| 9 | 3,111,341 | 3,113,660 |
| 10 | 458,563,912 | 460,270,906 |
| 11 | 45,438,888,365 to 123,676,449,000 | 123,845,593,020 |
| 12 | 6,081,237,892,789 to 60,283,836,380,304 | 60,306,473,488,314 |

The ranges for 11 and 12 lines come from extending the types of 10 lines by one element at a time. The count of pseudolines is published ([Rote, corrected Tables 1, 5 and 6](https://cgt-journal.org/index.php/cgt/article/view/88)). The count for ten straight lines follows from the published realizable eleven-point order types ([Aichholzer and Krasser, Table 1](https://publications.ist.tugraz.at/files/publications/geometry/ak-aoten-05a.pdf)).
