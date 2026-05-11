needsPackage "MonomialOrbits"
needsPackage "SimplicialComplexes"

-- isShelling
isShelling = method()
isShelling List := Boolean => facetList -> (
    F := apply(facetList, f -> set f);
    n := #F;
    if n <= 1 then return true;
    d := #(F#0);
    if not all(F, f -> #f == d) then (
        << "-- not pure: facets have unequal cardinality" << endl;
        return false
    );
    for i from 1 to n-1 do (
        freeV := set select(toList F#i, v ->
            any(0..i-1, k -> isSubset(F#i - set{v}, F#k)));
        for j from 0 to i-1 do (
            if isSubset(freeV, F#i * F#j) then (
                << "-- not a shelling at i=" << i << ", j=" << j << endl;
                return false
            )
        )
    );
    true
)

-- canExtend / findShelling
canExtend = (chosen, newFacet) -> (
    i := #chosen;
    if i == 0 then return true;
    freeV := set select(toList newFacet, v ->
        any(0..i-1, k -> isSubset(newFacet - set{v}, chosen#k)));
    if #freeV == 0 then return false;
    all(0..i-1, j -> not isSubset(freeV, newFacet * chosen#j))
);

findShellingRec = (allFacets, used, chosen) -> (
    n := #allFacets;
    if #chosen == n then return chosen;
    for idx from 0 to n-1 do (
        if not used#idx and canExtend(chosen, allFacets#idx) then (
            used#idx = true;
            result := findShellingRec(allFacets, used, append(chosen, allFacets#idx));
            if result =!= null then return result;
            used#idx = false
        )
    );
    null
);

findShelling = method()
findShelling List := facetList -> (
    F := apply(facetList, f -> set f);
    n := #F;
    if n == 0 then return {};
    d := #(F#0);
    if not all(F, f -> #f == d) then (
        << "-- not pure" << endl;
        return null
    );
    used := new MutableList from toList(n : false);
    result := findShellingRec(F, used, {});
    if result === null then null else apply(result, s -> sort toList s)
);

-- facetsFromPrimes
facetsFromPrimes = method()
facetsFromPrimes (Ring, List) := List => (R, primes) -> (
    n := numgens R;
    xs := gens R;
    idx := hashTable apply(n, i -> xs#i => i);
    apply(primes, P -> (
        gensP := if instance(P, MonomialIdeal) then first entries gens P
                 else if instance(P, List) then P
                 else error "expected Ideal or List";
        if not all(gensP, g -> idx#?g) then
            error "non-variable generator";
        primeIdx := set apply(gensP, v -> idx#v);
--        sort toList(set toList(0..n-1) - primeIdx)
        sort toList primeIdx
    ))
)

-- ===== TESTS =====
-*
<< "Test 1: triangle boundary as shelling" << endl;
<< isShelling {{1,2},{2,3},{1,3}} << endl;

<< "Test 2: two disjoint edges (should be false)" << endl;
<< isShelling {{1,2},{3,4}} << endl;

<< "Test 3: path P_4 as 1-complex" << endl;
<< isShelling {{1,2},{2,3},{3,4}} << endl;

<< "Test 4: boundary of tetrahedron" << endl;
<< isShelling {{1,2,3},{1,2,4},{1,3,4},{2,3,4}} << endl;

<< "Test 5: findShelling on tetrahedron boundary" << endl;
<< findShelling {{2,3,4},{1,3,4},{1,2,4},{1,2,3}} << endl;

<< "Test 6: findShelling on disjoint edges (should be null)" << endl;
<< findShelling {{1,2},{3,4}} << endl;

<< "Test 7: facetsFromPrimes on P_4 cover ideal" << endl;
R = QQ[x_1..x_4];
primes = {ideal(x_2,x_3), ideal(x_1,x_3), ideal(x_2,x_4)};
<< facetsFromPrimes(R, primes) << endl;

<< "Test 8: full pipeline on polarization of m^2 in 3 vars (W(K_3))" << endl;
T = QQ[a_1,a_2,b_1,b_2,c_1,c_2];
J = ideal(a_1*a_2, b_1*b_2, c_1*c_2, a_1*b_1, a_1*c_1, b_1*c_1);
P = decompose J;
<< "  # minimal primes = " << #P << endl;
FF = facetsFromPrimes(T, P);
<< "  facets = " << FF << endl;
<< "  shelling = " << findShelling FF << endl;

<< "Test 9: full pipeline on polarization of m^3 in 3 vars" << endl;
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
P2 = decompose J2;
<< "  # minimal primes = " << #P2 << endl;
FF2 = facetsFromPrimes(T2, P2);
<< "  # facets = " << #FF2 << endl;
shel = findShelling FF2;
<< "  shelling exists: " << (shel =!= null) << endl;
if shel =!= null then << "  first three facets in shelling: " << take(shel,3) << endl;
*-

end--
restart
load"shelling.m2"
load"slidingDepthComplexes.m2"
kk = ZZ/101
S = kk[a,b,c]
I0 = ideal"a4,b6,c7"
II = orbitRepresentatives(S,I0,{3,3,4,7}); #II
elapsedTime sII =  for I in II list if  not (first slidingDepth polarize I) then I else continue;#sII
#sII
I = polarize sII_0
testDepths = I->(
    n := numgens ring I;
    K := koszulComplex gens I;
    for i from 0 to numgens I - codim I -1 list(n - pdim (HH_i K))
    )
testDepths I
(ass HH_2 koszulComplex gens I)/codim
testDepths polarize sII_0
netList (A = ass (HH_1 koszulComplex gens polarize sII_0))

elapsedTime for I in sII list(
J = polarize I;
P = decompose J;
FF = facetsFromPrimes(ring J,P);
if findShelling FF === null then I else continue)


--the polarization of
--monomialIdeal(a^3,a^2*b,b^3,a^2*c,c^3,a*b^2*d,a*c^2*d^2,d^3)
--does not have sliding depth, but is shellable
