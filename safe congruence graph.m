// load “Q(sqrt(2)).m”;
// WARNING: The line above will take a long time to execute, but it is necessary to load some forms in the thesis.

//Let f be a newforms in some of the partitions D1, D2 or D3 defined in the files “Q(sqrt(2)).m”,“Q(sqrt(5)).m” ,“Q(sqrt(13)).m”,“Q(sqrt(37)).m”  and “Q(sqrt(61)).m” and which passes the supercuspidality test. Let us put an example, in the newspace decomposition D1 given in the file “Q(sqrt(2)).m”, there is only one orbit that passes the supercuspidality test. We can write one representative of it as:

f:=Eigenform(D1[1]);

//We want to determine if there is a safe level raising congruence between f (which has level N1=p7*p7) and another newform h in the decomposition D3 (so its level is p7*p7*p31b). Recall that p31b has input primes[11]

s:=11; //Index of the prime into consideration
K:=BaseField(f);
ZK:=Integers(K);

Fac:=Factorization((((HeckeEigenvalue(f,primes[s]))-Norm(primes[s])-1)*((HeckeEigenvalue(f,primes[s]))+Norm(primes[s])+1))*ZK);

//We define a subset of Fac consisting of the odd primes which do not divide the primes 7 and 31 and such that their residue characteristic is greater than 7

FF:=[];

for i in {1..#Fac} do
	if(Gcd(Characteristic(ResidueClassField(Fac[i][1])), Blev) eq 1 and Characteristic(ResidueClassField(Fac[i][1]))  gt 7 ) then
		Append(~FF,Fac[i][1]);			
	end if;
end for;

//For the primes in FF, we apply the irreducibility test given in Test 2.1.14:

Irrepri:=[];

for p in FF do
	k,Y:=ResidueClassField(p);
	_<z>:=PolynomialRing(k);
	for l in {16..70} do
		tr:=Y((HeckeEigenvalue(f,primes[l])));
		if(IsIrreducible(z^2-tr*z+Y(Norm(primes[l])))) then
			Append(~Irrepri, p);
			break;
		end if;
	end for;
end for;

//We apply the dihedral test given in Test 2.1.16

Goodpri:=Irrepri;

for p in Goodpri do
	k,Y:=ResidueClassField(p);
	J<x>:=PolynomialRing(F);
	_<z>:=PolynomialRing(k);
	pro:=1;
	for j in {1..#Omega} do
		Krel:=NumberField(x^2-Omega[j]);
		co:=0;
		for l in {16..70} do
			tr:=Y((HeckeEigenvalue(f,primes[l])));
			if(#Factorization(primesArray[l][3]*Integers(Krel)) eq 1 and Y((HeckeEigenvalue(f,primes[l]))) ne 0) then
				co:=co+1;
			end if;
		end for;
		pro:=pro*co;
	end for;
	if(pro eq 0) then
		Exclude(~Goodpri,p);
	end if;
end for;

//If the orbit [f]  passes the previous two tests (which is to say, that the sequence Goodpri is nonempty), we can study which level raising forms in Di is the level raising form (in the previous example, it would be D3). Now, we study the newforms in D which are possible level raising forms for f, so we apply here Procedure 2.1.19:

D:=D3;
for p in Goodpri do
	p;
	Cand:=[];
	k,Y:=ResidueClassField(p);
	_<z>:=PolynomialRing(k);
	for t in {1..#D} do
		J<x>:=PolynomialRing(GF(#k));
		if(IsDivisibleBy(J!CharacteristicPolynomial(HeckeOperator(D[t],primes[16])),J!CharacteristicPolynomial(Y((HeckeEigenvalue(f,primes[16])))))) then
			Append(~Cand,t);
		end if;
	end for;	
	if(#Cand ne 0) then
		for u in Cand do
			for h in {16..26} do
				if(not IsDivisibleBy(J!CharacteristicPolynomial(HeckeOperator(D[u],primes[h])),J!CharacteristicPolynomial(Y((HeckeEigenvalue(f,primes[h])))))) then 
					Exclude(~Cand, u);
					break;
				end if;			
			end for;
		end for;
	end if;
	Cand;
end for;

//We choose 16 for the starting element of the loops since all the elements of the form primes[i] for an integer i greater or equal than 16 are unramified in the field Q(sqrt(2)), Q(sqrt(5)), Q(sqrt(13)), Q(sqrt(37)) and Q(sqrt(61)) and they do not divide the level of any newform, therefore, they can be used for all the orbits studied in the thesis.

//In the case of the form f described in the beginning of the file, if we denote as P and P’ the primes in the sequence “Goodpri”, then [h_15] is the one and only form which is a level raising modulo P, and similarly with [h_16] and P’. Since the two orbits are mutual twists by psi7, in the thesis it is only marked the safe congruence [h_15] when showing the safe congruence graph.
