import Mathlib
namespace PythSupport

private theorem ratio {p : ℕ} [Fact p.Prime] {a b d : ZMod p}
    (hb : b≠0) (h : a^2=d*b^2) : IsSquare d := by
  refine ⟨a/b,?_⟩;field_simp;linear_combination -h

private theorem three_class {p : ℕ} [Fact p.Prime] (hp : 3<p)
    (h8 : p%8=1 ∨ p%8=3) (h3 : IsSquare (3:ZMod p)) :
    p%24=1 ∨ p%24=11 := by
  have one : ∀ z : ZMod 3, z≠0 → (IsSquare z ↔ z=1) := by decide
  have nz : (p:ZMod 3)≠0 := by
    intro h;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1
      ((ZMod.natCast_eq_zero_iff ..).1 h);omega
  rcases h8 with e|e
  · have H := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) (by decide : 3≠2)).1 h3
    have H' := (one _ nz).1 H
    have h := congrArg ZMod.val H'; change p%3=1 at h;omega
  · have H := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p%4=3) (by decide : 3%4=3) (by omega : p≠3)).1 h3
    have h : p%3≠1 := by
      intro h;apply H;apply (one _ nz).2;apply ZMod.val_injective;exact h
    have hn : p%3≠0 := by intro h;apply nz;apply ZMod.val_injective;exact h
    omega

private theorem minus_three {p : ℕ} [Fact p.Prime] (hp : 3<p) (h : IsSquare (-3:ZMod p)) :
    p%3=1 := by
  obtain ⟨b,hb⟩ := h
  have two : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0;intro e
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 e);omega
  have three : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0;intro e
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff ..).1 e);omega
  let z := (b-1)/2
  have hz : z^2+z+1=0 := by dsimp [z];field_simp;linear_combination -hb
  have hz0 : z≠0 := by intro e;simp [e] at hz
  have hz1 : z≠1 := by intro e;rw [e] at hz;apply three;linear_combination hz
  have hpow : z^3=1 := by linear_combination (z-1)*hz
  have ho : orderOf z=3 := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hpow) |>.resolve_left
    (fun e => hz1 (orderOf_eq_one_iff.mp e))
  have hd := ZMod.orderOf_dvd_card_sub_one hz0
  rw [ho] at hd; omega

theorem classes {u v p : ℕ} (hcp : u.Coprime v) (hle : v≤u)
    (hu : IsSquare u) (hv : IsSquare v) (hd : IsSquare (u-v)) (hpp : p.Prime) (hp : 3<p) :
    (p∣u+v → p%8=1) ∧ (p∣2*u+v → p%24=1 ∨ p%24=11) ∧
    (p∣u+2*v → p%24=1 ∨ p%24=19) := by
  letI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨d,hd⟩ := hd
  have hA := congrArg (fun x : ℕ => (x:ZMod p)) ha
  have hB := congrArg (fun x : ℕ => (x:ZMod p)) hb
  have hD := congrArg (fun x : ℕ => (x:ZMod p)) hd
  simp only [Nat.cast_mul,Nat.cast_sub hle] at hA hB hD
  have sep : ¬((u:ZMod p)=0 ∧ (v:ZMod p)=0) := by
    rintro ⟨e,f⟩;exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt ((ZMod.natCast_eq_zero_iff ..).1 e)
      ((ZMod.natCast_eq_zero_iff ..).1 f) hcp
  have q2 := ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)
  refine ⟨?_,?_,?_⟩ <;> intro H <;> have h := (ZMod.natCast_eq_zero_iff ..).2 H <;>
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  · have bn : (b:ZMod p)≠0 := by intro e;simp [e] at hB;exact sep ⟨by simpa [hB] using h,hB⟩
    have h1 := ZMod.exists_sq_eq_neg_one_iff.mp (ratio bn (show (a:ZMod p)^2= -1*b^2 by linear_combination -hA-hB+h))
    have h2 := q2.mp (ratio bn (show (d:ZMod p)^2= -2*b^2 by linear_combination -hD-2*hB+h))
    omega
  · have an : (a:ZMod p)≠0 := by intro e;simp [e] at hA;exact sep ⟨hA,by simpa [hA] using h⟩
    apply three_class hp
    · exact q2.mp (ratio an (show (b:ZMod p)^2= -2*a^2 by linear_combination -hB-2*hA+h))
    · exact ratio an (show (d:ZMod p)^2= 3*a^2 by linear_combination -hD+3*hA-h)
  · have bn : (b:ZMod p)≠0 := by intro e;simp [e] at hB;exact sep ⟨by simpa [hB] using h,hB⟩
    have H1 := q2.mp (ratio bn (show (a:ZMod p)^2= -2*b^2 by linear_combination -hA-2*hB+h))
    have H2 := minus_three hp (ratio bn (show (d:ZMod p)^2= -3*b^2 by linear_combination -hD-3*hB+h))
    omega
theorem disjoint {u v : ℕ} (hc : u.Coprime v) (hv : 3∣v) :
    (u+v).Coprime (2*u+v) ∧ (u+v).Coprime (u+2*v) ∧ (2*u+v).Coprime (u+2*v) := by
  have H (p : ℕ) (hp : p.Prime) : ¬((u:ZMod p)=0 ∧ (v:ZMod p)=0) := by
    rintro ⟨e,f⟩;exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).1 e)
      ((ZMod.natCast_eq_zero_iff ..).1 f) hc
  refine ⟨Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩ <;>
    intro p hp hx hy <;> letI : Fact p.Prime := ⟨hp⟩ <;>
    have h := (ZMod.natCast_eq_zero_iff ..).2 hx <;>
    have k := (ZMod.natCast_eq_zero_iff ..).2 hy <;>
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h k
  · exact H p hp ⟨by linear_combination k-h,by linear_combination 2*h-k⟩
  · exact H p hp ⟨by linear_combination 2*h-k,by linear_combination k-h⟩
  · have nz : (3:ZMod p)≠0 := by
      intro e
      have ep : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff ..).1 e)
      have vz : (v:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).2 (ep ▸ hv)
      exact H p hp ⟨by simpa [vz] using k,vz⟩
    exact H p hp ⟨(mul_eq_zero.mp (show (3:ZMod p)*u=0 by linear_combination 2*h-k)).resolve_left nz,
      (mul_eq_zero.mp (show (3:ZMod p)*v=0 by linear_combination 2*k-h)).resolve_left nz⟩

private theorem residue_witness {N d : ℕ} (hn : N≠0) (hN : N%24≠1)
    (hs : d*d%24=1) (h : ∀ p ∈ N.primeFactors, p%24=1 ∨ p%24=d) :
    ∃ p ∈ N.primeFactors, p%24=d ∧ Odd (N.factorization p) := by
  by_contra! hno
  have each (p) (hp : p∈N.primeFactors) : (p:ZMod 24)^(N.factorization p)=1 := by
    rcases h p hp with h1|hd
    · have h' : (p:ZMod 24)=1 := by apply ZMod.val_injective;exact h1
      simp [h']
    · obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp (hno p hp hd)
      have h' : (p:ZMod 24)^2=1 := by
        apply ZMod.val_injective
        rw [pow_two,ZMod.val_mul,ZMod.val_natCast]
        change p%24 * (p%24) %24=1
        rwa [hd]
      rw [hj,←two_mul,pow_mul,h',one_pow]
  have e := congrArg (fun n : ℕ => (n:ZMod 24)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at e
  rw [Finset.prod_eq_one each] at e
  exact hN (congrArg ZMod.val e)

private theorem residues (a b d : Fin 24) :
    (a.val^2)%24=(b.val^2+d.val^2)%24 → a.val^2%3≠0 → b.val^2%3=0 →
    b.val^2%2=1 → a.val^2%24=1 ∧ b.val^2%24=9 := by revert a b d; decide +kernel

theorem odd_primes {u v : ℕ} (hc : u.Coprime v) (hle : v<u) (h3 : 3∣v)
    (hvodd : v%2=1) (su : IsSquare u) (sv : IsSquare v) (sd : IsSquare (u-v)) :
    (∃ p ∈ (u+v).primeFactors, p%24=17 ∧ Odd ((u+v).factorization p)) ∧
    (∃ p ∈ (2*u+v).primeFactors, p%24=11 ∧ Odd ((2*u+v).factorization p)) ∧
    (∃ p ∈ (u+2*v).primeFactors, p%24=19 ∧ Odd ((u+2*v).factorization p)) := by
  have hu3 : ¬3∣u := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3 hc
  obtain ⟨a,ha⟩ := su
  obtain ⟨b,hb⟩ := sv
  obtain ⟨d,hd⟩ := sd
  have sums : a^2=b^2+d^2 := by rw [pow_two,pow_two,pow_two,←ha,←hb,←hd];omega
  let ar : Fin 24 := ⟨a%24,Nat.mod_lt _ (by decide)⟩
  let br : Fin 24 := ⟨b%24,Nat.mod_lt _ (by decide)⟩
  let dr : Fin 24 := ⟨d%24,Nat.mod_lt _ (by decide)⟩
  have red (x : ℕ) : (x%24)^2%24 = x^2%24 := (Nat.pow_mod ..).symm
  have red3 (x : ℕ) : (x%24)^2%3 = x^2%3 := by
    have e := congrArg (·%3) (red x);simpa [Nat.mod_mod_of_dvd _ (by decide : 3∣24)] using e
  have red2 (x : ℕ) : (x%24)^2%2 = x^2%2 := by
    have e := congrArg (·%2) (red x);simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣24)] using e
  have H := residues ar br dr (by change (a%24)^2%24=((b%24)^2+(d%24)^2)%24
                                  rw [red,sums,Nat.add_mod,Nat.add_mod ((b%24)^2),red,red])
    (by change (a%24)^2%3≠0;rw [red3,pow_two,←ha];exact fun h => hu3 (Nat.dvd_of_mod_eq_zero h))
    (by change (b%24)^2%3=0;rw [red3,pow_two,←hb];exact Nat.mod_eq_zero_of_dvd h3)
    (by change (b%24)^2%2=1;rw [red2,pow_two,←hb];exact hvodd)
  obtain ⟨ur,vr⟩ := H
  change (a%24)^2%24=1 at ur
  change (b%24)^2%24=9 at vr
  rw [red,pow_two,←ha] at ur
  rw [red,pow_two,←hb] at vr
  have loc (p : ℕ) (hp : p.Prime) (hg : 3<p) := classes hc hle.le ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩ hp hg
  let N := (u+v)/2
  have dbl : u+v=2*N := by dsimp [N];omega
  have nmod : N%12=5 := by dsimp [N];omega
  have n3 : N%3=2 := by omega
  have large (p M : ℕ) (hp : p∈M.primeFactors) (hm2 : M%2=1) (hm3 : M%3≠0) : 3<p := by
    obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    interval_cases p <;> norm_num at * <;> omega
  have n8 : N%2=1 := by omega
  obtain ⟨p,hp,hpr,he⟩ := residue_witness (N:=N) (d:=17) (by omega) (by omega) (by decide) (by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hg := large _ _ hp n8 (by omega)
    have hdv := Nat.dvd_of_mem_primeFactors hp
    have h8 := (loc p pp hg).1 (dbl ▸ hdv.trans (dvd_mul_left ..))
    have hnp : p%3≠0 := by intro e;have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero e) hdv;omega
    omega)
  refine ⟨⟨p,Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,dbl ▸ (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left ..),by omega⟩,hpr,?_⟩,?_,?_⟩
  · rw [dbl,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (show ¬p∣2 by intro hdv;have := Nat.le_of_dvd (by decide : 0<2) hdv;omega),zero_add]
    exact he
  · apply residue_witness (by omega) (by omega) (by decide)
    intro p h; exact (loc p (Nat.prime_of_mem_primeFactors h) (large _ _ h (by omega) (by omega))).2.1 (Nat.dvd_of_mem_primeFactors h)
  · apply residue_witness (by omega) (by omega) (by decide)
    intro p h; exact (loc p (Nat.prime_of_mem_primeFactors h) (large _ _ h (by omega) (by omega))).2.2 (Nat.dvd_of_mem_primeFactors h)
end PythSupport
#print axioms PythSupport.classes
#print axioms PythSupport.disjoint
#print axioms PythSupport.odd_primes
