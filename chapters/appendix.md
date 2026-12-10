# Appendix

## Insertion sort as a compact certification exercise

Insertion sort recursively sorts the tail and inserts the head. Require two properties: the result is sorted and it is a permutation of the input. The sorted empty list satisfies the first but is not an acceptable result for arbitrary nonempty input. Parameterize the comparison and name the laws needed by the proof.

**Worked example.** Insert 3 into [1,3,5]. It passes 1 and can be put next to the existing 3, giving [1,3,3,5]. Stability is a separate property: in this right-to-left recursive sort, insert an earlier record before equal-key records of the recursively sorted tail to preserve original order. A statement only about numbers cannot distinguish equal-key records with different identities.

### Exam check

**Question.** Why does checking length preservation not replace proving permutation?

**Answer.** A length-preserving implementation can replace one value with another. A permutation proof preserves contents and multiplicities, not just aggregate length.
