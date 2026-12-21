import Triangle
import Mathlib
namespace Carrier
open UniqueFactorizationMonoid
/-- m=u-v, n=v, so M=m+n is u. -/
def a : Fin 6 → ℕ := ![0,1,1,1,2,1]
def b : Fin 6 → ℕ := ![1,0,1,2,3,3]
def L (m n : ℕ) (i : Fin 6) := a i*m+b i*n
def full (m n : ℕ) := ∏ i : Fin 6,L m n i
private theorem pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (i : Fin 6) :
    0<L m n i := by fin_cases i <;> simp [L,a,b] <;> omega

private theorem det_table : ∀ i j : Fin 6, i≠j →
  a i*b j+1=a j*b i ∨ a i*b j+2=a j*b i ∨ a i*b j+3=a j*b i ∨
  a j*b i+1=a i*b j ∨ a j*b i+2=a i*b j ∨ a j*b i+3=a i*b j := by decide

theorem collision {m n p : ℕ} (hc : m.Coprime n) (hp : p.Prime) (hl : 5≤p)
    {i j : Fin 6} (hi : p∣L m n i) (hj : p∣L m n j) : i=j := by
  by_contra hij
  letI : Fact p.Prime := ⟨hp⟩
  let d : ZMod p := (a i:ZMod p)*b j-(a j:ZMod p)*b i
  have hd : d≠0 := by
    intro hz
    obtain ⟨k,hk,h⟩ : ∃ k : ℕ, 1≤k ∧ k≤3 ∧
        (a i*b j+k=a j*b i ∨ a j*b i+k=a i*b j) := by
      rcases det_table i j hij with h|h|h|h|h|h
      all_goals first | exact ⟨1,by decide,by decide,Or.inl h⟩ | exact ⟨2,by decide,by decide,Or.inl h⟩ | exact ⟨3,by decide,by decide,Or.inl h⟩ | exact ⟨1,by decide,by decide,Or.inr h⟩ | exact ⟨2,by decide,by decide,Or.inr h⟩ | exact ⟨3,by decide,by decide,Or.inr h⟩
    obtain ⟨hk',h⟩ := h
    dsimp [d] at hz
    have H : (k:ZMod p)=0 := by
      rcases h with h|h
      all_goals have hh := congrArg (fun z : ℕ => (z:ZMod p)) h
      all_goals push_cast at hh
      · linear_combination hh-hz
      · linear_combination hh+hz
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff ..).mp H);omega
  have x := (ZMod.natCast_eq_zero_iff ..).mpr hi
  have y := (ZMod.natCast_eq_zero_iff ..).mpr hj
  simp only [L,Nat.cast_add,Nat.cast_mul] at x y
  have hm : d*(m:ZMod p)=0 := by dsimp [d];linear_combination (b j:ZMod p)*x-(b i:ZMod p)*y
  have hn : d*(n:ZMod p)=0 := by dsimp [d];linear_combination (a i:ZMod p)*y-(a j:ZMod p)*x
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).mp ((mul_eq_zero.mp hm).resolve_left hd))
    ((ZMod.natCast_eq_zero_iff ..).mp ((mul_eq_zero.mp hn).resolve_left hd)) hc

def hits (p m n : ℕ) := Finset.univ.filter fun i : Fin 6 => p∣L m n i
private theorem mask2 : ∀ m n : Fin 2, (m.val≠0 ∨ n.val≠0) → (hits 2 m n).card≤2 := by decide
private theorem mask3 : ∀ m n : Fin 3, (m.val≠0 ∨ n.val≠0) → (hits 3 m n).card≤3 := by decide

theorem occupancy {m n p : ℕ} (hc : m.Coprime n) (hp : p.Prime) :
    (hits p m n).card ≤ (if p=2 then 2 else if p=3 then 3 else 1) := by
  have red : hits p m n=hits p (m%p) (n%p) := by
    ext i
    simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dvd_iff_mod_eq_zero,L]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (b i),Nat.add_mod (a i*(m%p))]
    simp [Nat.mul_mod]
  have sep : m%p ≠ 0 ∨ n%p≠0 := by
    by_contra! h
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2) hc
  by_cases h : p=2
  · subst p; rw [red];exact mask2 ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ sep
  by_cases h' : p=3
  · subst p;rw [red];exact mask3 ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ sep
  simp only [if_neg h,if_neg h']
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have h5 : 5≤p := by by_contra! hn;interval_cases p <;> norm_num at *
  exact collision hc hp h5 (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
theorem radical_product {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (∏ i : Fin 6, radical (L m n i)) ∣ 18*radical (full m n) := by
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun _ _ => radical_ne_zero))
    (mul_ne_zero (by decide) radical_ne_zero)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod_apply (fun _ _ => radical_ne_zero),
      Nat.factorization_mul (by decide) radical_ne_zero, Finsupp.add_apply]
    have hsum : (∑ i : Fin 6,(radical (L m n i)).factorization p) ≤ (hits p m n).card := by
      classical
      rw [hits,Finset.card_filter]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · exact squarefree_radical.natFactorization_le_one _
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h (hd.trans radical_dvd_self))]
    by_cases hz : (hits p m n).Nonempty
    · obtain ⟨i,hi⟩ := hz
      have hf : full m n≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (pos hm hn j).ne')
      have hrad : p ∣ radical (full m n) :=
        (dvd_radical_iff_of_irreducible hp.prime.irreducible hf).mpr
          ((Finset.mem_filter.mp hi).2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      have hp1 := hp.factorization_pos_of_dvd radical_ne_zero hrad
      have ho := occupancy hc hp
      by_cases h : p=2
      · subst p; norm_num at ho
        have e : 1 ≤ (18:ℕ).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by decide) (by decide)
        omega
      by_cases h' : p=3
      · subst p; norm_num at ho
        have e : 2 ≤ (18:ℕ).factorization 3 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by decide)).mp (by decide)
        omega
      simp [h,h'] at ho
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hz] at hsum
      rw [Finset.card_empty] at hsum
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _

/-- All but one of the six linear forms are at least M/2. -/
theorem one_small {m n : ℕ} : ∃ t : Fin 6, ∀ i : Fin 6, i≠t → m+n ≤ 2*L m n i := by
  by_cases h : m≤n
  · refine ⟨1,?_⟩; intro i hi;fin_cases i <;> simp_all [L,a,b] <;> omega
  · refine ⟨0,?_⟩; intro i hi;fin_cases i <;> simp_all [L,a,b] <;> omega

theorem single_carrier {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (j : Fin 6) (hs : ∀ i : Fin 6, i≠j → Squarefree (L m n i)) :
    (m+n)^4 ≤ 288*radical (full m n) := by
  classical
  obtain ⟨t,ht⟩ := one_small (m:=m) (n:=n)
  let A := (Finset.univ : Finset (Fin 6)).erase j |>.erase t
  have ha : 4≤A.card := by
    exact (show 4 ≤ ((Finset.univ : Finset (Fin 6)).erase j).card - 1 by simp).trans Finset.pred_card_le_card_erase
  have H := Finset.exists_subset_card_eq ha
  obtain ⟨B,hB,hcard⟩ := H
  have hp (i) (hi : i∈B) : m+n ≤ 2*radical (L m n i) := by
    have H := hB hi
    obtain ⟨hit,H⟩ := Finset.mem_erase.mp H
    obtain ⟨hij,_⟩ := Finset.mem_erase.mp H
    have hdiv := (hs i hij).isRadical.dvd_radical (pos hm hn i).ne'
    exact (ht i hit).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.radical_pos _) hdiv))
  have hb : (∏ i ∈ B, radical (L m n i)) ∣ ∏ i : Fin 6, radical (L m n i) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ B)
  have hh := Nat.le_of_dvd (show 0<18*radical (full m n) by positivity) (hb.trans (radical_product hm hn hc))
  calc
    (m+n)^4 = ∏ _i ∈ B, (m+n) := by simp [hcard]
    _ ≤ ∏ i ∈ B, 2*radical (L m n i) := Finset.prod_le_prod' hp
    _ = 16*(∏ i ∈ B, radical (L m n i)) := by rw [Finset.prod_mul_distrib];simp [hcard]
    _ ≤ _ := by omega
theorem two_carriers {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (j k : Fin 6) (hjk : j≠k) (w : ℕ)
    (hw : ∀ i : Fin 6, i≠j → i≠k → w≤L m n i)
    (hs : ∀ i : Fin 6, i≠j → i≠k → Squarefree (L m n i)) :
    (m+n)^3*w*radical (L m n j*L m n k) ≤ 144*radical (full m n) := by
  classical
  obtain ⟨t,ht⟩ := one_small (m:=m) (n:=n)
  let A := ((Finset.univ : Finset (Fin 6)).erase j).erase k
  have ha : A.card=4 := by simp [A,hjk.symm]
  have h3 : 3≤(A.erase t).card := (by omega : 3≤A.card-1).trans Finset.pred_card_le_card_erase
  obtain ⟨B,hB,hcard⟩ := Finset.exists_subset_card_eq h3
  have sub : B⊆A := hB.trans (Finset.erase_subset ..)
  obtain ⟨l,hl,hlB⟩ : ∃ l ∈ A, l ∉ B := by
    by_contra! h
    have := Finset.card_le_card (show A⊆B from h)
    omega
  let f := fun i => radical (L m n i)
  have he (i) (hi : i∈A) : L m n i≤f i := by
    have H := Finset.mem_erase.mp hi
    have H' := Finset.mem_erase.mp H.2
    exact Nat.le_of_dvd (Nat.radical_pos _) ((hs _ H'.1 H.1).isRadical.dvd_radical (pos hm hn i).ne')
  have hw' : w≤f l := (hw _ (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      (Finset.mem_erase.mp hl).1).trans (he l hl)
  have hb : (m+n)^3 ≤ 8*B.prod f := calc
    _ = ∏ _i ∈ B,(m+n) := by simp [hcard]
    _ ≤ ∏ i ∈ B,2*f i := Finset.prod_le_prod' (fun i hi =>
      (ht i (Finset.mem_erase.mp (hB hi)).1).trans (Nat.mul_le_mul_left _ (he i (sub hi))))
    _ = _ := by rw [Finset.prod_mul_distrib];simp [hcard]
  have hd := Finset.prod_dvd_prod_of_subset (insert l B) A f (Finset.insert_subset hl sub)
  rw [Finset.prod_insert hlB] at hd
  have hApos : 0<A.prod f := Finset.prod_pos (fun i _ => Nat.radical_pos _)
  have hsum : f j*(f k*A.prod f)=∏ i : Fin 6,f i := by
    dsimp [A]
    rw [Finset.mul_prod_erase _ _ (by simp [hjk.symm]),Finset.mul_prod_erase _ _ (by simp)]
  have hrad : radical (L m n j*L m n k) ≤ f j*f k := Nat.le_of_dvd (by dsimp [f];positivity) radical_mul_dvd
  have allbound := Nat.le_of_dvd (show 0<18*radical (full m n) by positivity) (radical_product hm hn hc)
  calc
    _ ≤ (8*B.prod f)*f l*(f j*f k) := Nat.mul_le_mul (Nat.mul_le_mul hb hw') hrad
    _ = 8*((f l*B.prod f)*(f j*f k)) := by ring
    _ ≤ 8*(A.prod f*(f j*f k)) := by gcongr;exact Nat.le_of_dvd hApos hd
    _ = 8*(∏ i : Fin 6,f i) := by rw [←hsum];ring
    _ ≤ _ := by dsimp [f] at *;omega
/-- The factor 3 accounts for reduction of the two integer triangle coordinates. -/
theorem triangle {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    let U := m+n
    let s := Triangle.S U n
    let t := Triangle.T U n
    let g := s.gcd t
    let x := s/g
    let y := t/g
    x.Coprime y ∧ IsSquare (Triangle.Q x y) ∧ x+y≤3*U^2 ∧
      radical (full m n) ≤ 3*radical (x*y*(x+y)) := by
  let U := m+n
  let s := Triangle.S U n
  let t := Triangle.T U n
  let g := s.gcd t
  let x := s/g
  let y := t/g
  change x.Coprime y ∧ IsSquare (Triangle.Q x y) ∧ x+y≤3*U^2 ∧ _
  have hu : n<U := by dsimp [U];omega
  have hc' : U.Coprime n := Nat.coprime_add_self_left.mpr hc
  have hgs := Nat.gcd_dvd_left s t
  have hgt := Nat.gcd_dvd_right s t
  have hs : x*g=s := Nat.div_mul_cancel hgs
  have ht : y*g=t := Nat.div_mul_cancel hgt
  have hsp : 0<s := by dsimp [s,Triangle.S,U];positivity
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hsp
  have hg3 : g≤3 := Nat.le_of_dvd (by decide) (Triangle.gcd_dvd_three U n hu.le hc')
  have sq : Triangle.Q x y*g^2=(Triangle.Q U n)^2 := by
    rw [←(Triangle.identities U n hu.le).1]; change _ = Triangle.Q s t; rw [←hs,←ht]; unfold Triangle.Q;ring
  obtain ⟨z,hz⟩ : g ∣ Triangle.Q U n :=
    (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (by rw [←sq];exact dvd_mul_left ..)
  have he : full m n=s*t*(s+t) := by
    dsimp [full,L,s,t,Triangle.S,Triangle.T,U]
    simp [Fin.prod_univ_succ,a,b];ring
  refine ⟨Nat.coprime_div_gcd_div_gcd hg,⟨z,?_⟩,?_,?_⟩
  · rw [hz,mul_pow,mul_comm (g^2)] at sq
    exact (Nat.eq_of_mul_eq_mul_right (by positivity : 0<g^2) sq).trans (pow_two _)
  · have hh : x+y ≤ s+t := Nat.add_le_add (Nat.div_le_self ..) (Nat.div_le_self ..)
    apply hh.trans
    unfold s t Triangle.S Triangle.T U
    simp; nlinarith
  · rw [he,←hs,←ht,show x*g*(y*g)*(x*g+y*g)=g^3*(x*y*(x+y)) by ring]
    calc
      _ ≤ radical (g^3)*radical (x*y*(x+y)) := Nat.le_of_dvd (by positivity) radical_mul_dvd
      _ ≤ _ := by
        rw [radical_pow _ (by decide : 3≠0)]
        exact Nat.mul_le_mul_right _ ((Nat.radical_le_self_iff.mpr hg.ne').trans hg3)

theorem one_triangle {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (j : Fin 6) (hs : ∀ i : Fin 6, i≠j → Squarefree (L m n i)) :
    let s := Triangle.S (m+n) n
    let t := Triangle.T (m+n) n
    let x := s/(s.gcd t)
    let y := t/(s.gcd t)
    (x+y)^2 ≤ 7776*radical (x*y*(x+y)) := by
  obtain ⟨_,_,hh,hr⟩ := triangle hm hn hc
  have hb := single_carrier hm hn hc j hs
  have he := Nat.pow_le_pow_left hh 2
  nlinarith only [he,hb,hr]

end Carrier
#print axioms Carrier.radical_product
#print axioms Carrier.single_carrier
#print axioms Carrier.two_carriers

#print axioms Carrier.triangle
#print axioms Carrier.one_triangle
