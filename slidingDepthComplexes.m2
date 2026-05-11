needsPackage "Complexes";

-- slidingDepth: test the Herzog-Vasconcelos-Villarreal sliding depth condition
-- for an ideal I = (f_1,...,f_m) in a polynomial ring R of dimension d.
-- SD requires depth H_i(f; R) >= d - m + i for all i >= 0.
-- Uses the new Complexes package (M2 1.25+).
-- Assumes R is a polynomial ring; depth M = dim R - pdim M by Auslander-Buchsbaum.

slidingDepth = method(Options => {Verbose => false})
slidingDepth Ideal := opts -> I -> (
    R := ring I;
    if not isPolynomialRing R then
        error "this routine assumes the ambient ring is a polynomial ring";
    d := dim R;
    f := first entries mingens I;
    m := #f;
    g := codim I;
    K := koszulComplex f;
    depths := new MutableList from toList(m+1 : null);
    bounds := new MutableList from toList(m+1 : null);
    ok := true;
    for i from 0 to m do (
        H := prune HH_i K;
        bounds#i = d - m + i;
        depths#i = if H == 0 then infinity else d - pdim H;
        if depths#i < bounds#i then ok = false;
    );
    if opts.Verbose then (
        << "  dim R = " << d << ",  # generators m = " << m
            << ",  ht I = " << g << ",  dim R/I = " << d - g << endl;
        << "  ----------------------------------------" << endl;
        << "   i | depth H_i | bound d-m+i | OK?" << endl;
        << "  ----------------------------------------" << endl;
        for i from 0 to m do (
            depStr := if depths#i === infinity then "  inf" else toString depths#i;
            << "   " << i << " | " << depStr << "       | "
                << bounds#i << "           | " << (depths#i >= bounds#i) << endl;
        );
        << "  ----------------------------------------" << endl;
        << "  Sliding depth: " << ok << endl;
    );
    (ok, toList depths, toList bounds)
);

-*
-- =================== TESTS ===================

<< "===== Test A: regular sequence (CI), SD trivially =====" << endl;
R = QQ[x,y,z];
slidingDepth ideal(x,y,z);

<< endl << "===== Test B: m^2 in 3 variables =====" << endl;
slidingDepth (ideal vars R)^2;

<< endl << "===== Test C: polarization of m^2 in 3 vars (W(K_3) edge ideal) =====" << endl;
T = QQ[a_1,a_2,b_1,b_2,c_1,c_2];
J = ideal(a_1*a_2, b_1*b_2, c_1*c_2, a_1*b_1, a_1*c_1, b_1*c_1);
slidingDepth J;

<< endl << "===== Test D: polarization of m^3 in 3 vars =====" << endl;
T2 = QQ[x_(1,1),x_(1,2),x_(1,3),x_(2,1),x_(2,2),x_(2,3),x_(3,1),x_(3,2),x_(3,3)];
J2 = ideal(
    x_(1,1)*x_(1,2)*x_(1,3),
    x_(1,1)*x_(1,2)*x_(2,1),
    x_(1,1)*x_(1,2)*x_(3,1),
    x_(1,1)*x_(2,1)*x_(2,2),
    x_(1,1)*x_(3,1)*x_(3,2),
    x_(1,1)*x_(2,1)*x_(3,1),
    x_(2,1)*x_(2,2)*x_(2,3),
    x_(2,1)*x_(2,2)*x_(3,1),
    x_(2,1)*x_(3,1)*x_(3,2),
    x_(3,1)*x_(3,2)*x_(3,3)
);
slidingDepth J2;
*-
end--
