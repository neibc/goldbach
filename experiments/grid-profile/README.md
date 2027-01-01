# Grid profiles for four real values

This supplement checks the table in *Polynomials taking few values on consecutive integers*. Run the following command in this directory with Python 3.10 or later.

```sh
python3 -B profiles.py
```

The program uses only the standard library. It prints four rows and exits with an error if any entry differs from the table.

For each degree bound \(d=1,\ldots,7\), the script enumerates the nonconstant words of length \(d+1\) over each displayed set. Each word has a unique interpolating polynomial of degree at most \(d\). The vanishing forward difference of order \(d+1\) gives the next value exactly. The first index where the polynomial leaves the set is the length of the admissible word. The largest such length is \(W(A,d)\). A separate Lagrange calculation checks the longest witness and its first value outside the set.

The second column of numbers uses [Filmus's Theorem 1.2](https://arxiv.org/pdf/2203.04760#page=2). All arithmetic is integral. The finite examples illustrate the dependence on the positions of the four values. The proofs of the general bounds and of eventual periodicity in the paper are independent of this calculation.
