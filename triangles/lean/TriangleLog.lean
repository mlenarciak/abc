import TriangleComparisons

/-!
# Failure of every fixed logarithmic correction

A fixed-prime form of the pigeonhole argument of Stewart and Tijdeman,
*On the Oesterlé–Masser conjecture*, p. 256. We take L to be a power of
two, so the modulus L^d needs no rounding. After canceling the common
factor we apply the explicit reverse comparison in TriangleComparisons.
-/

namespace TriangleArticle.Endpoint

open UniqueFactorizationMonoid
open TriangleKernel (F)

noncomputable section

variable {d L : ℕ}

def p (i : Fin d) : ℕ := Nat.nth Nat.Prime (i.val+1)
def base (d : ℕ) := ∏ i : Fin d, p i
private def value (e : Fin d → Fin (L+1)) := ∏ i, p i ^ (e i).val

private theorem prime (i : Fin d) : (p i).Prime := Nat.prime_nth_prime _

theorem base_pos (d : ℕ) : 0 < base d :=
  Finset.prod_pos fun i _ => (prime i).pos

private theorem base_odd (d : ℕ) : Nat.Coprime 2 (base d) := by
  apply Nat.Coprime.prod_right
  intro i _
  have lt : 2 < p i := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos _)
  exact (prime i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) lt) |>.symm

private theorem value_pos (e : Fin d → Fin (L+1)) : 0 < value e :=
  Finset.prod_pos fun i _ => pow_pos (prime i).pos _

private theorem value_dvd (e : Fin d → Fin (L+1)) : value e ∣ (base d)^L := by
  unfold base value
  rw [← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (Nat.le_of_lt_succ (e i).isLt)

private theorem valuation (e : Fin d → Fin (L+1)) (i : Fin d) :
    (value e).factorization (p i) = (e i).val := by
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (prime j).ne_zero),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [(prime i).factorization_self,Nat.factorization_pow]
  · intro j _ hj
    have ne : p j ≠ p i := by
      intro he
      have hh := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective he
      exact hj (Fin.ext (Nat.succ.inj hh))
    simp [Nat.factorization_pow,(prime j).factorization,Ne.symm ne]

private theorem same_bin {x y : ℕ} (hx : 0 < x)
    (h : Nat.log 2 x = Nat.log 2 y) : y < 2*x := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  rw [← h,pow_succ'] at hh
  exact lt_of_lt_of_le hh (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hx.ne'))

/-- Matching the dyadic interval as well as the residue costs two
extra fixed primes. We gain the useful condition c < 2b. -/
private theorem collision (hl : 0 < L) (hp : base (d+2) ≤ L) :
    ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < 2*b ∧
      b ∣ base (d+2) ^ L ∧ c ∣ base (d+2) ^ L ∧ b ≡ c [MOD L^d] := by
  have bins (e : Fin (d+2) → Fin (L+1)) : Nat.log 2 (value e) < L^2 := by
    apply Nat.log_lt_of_lt_pow (value_pos e).ne'
    have h1 := Nat.le_of_dvd (pow_pos (base_pos _) _) (value_dvd e)
    have h2 : base (d+2) < 2^L := lt_of_le_of_lt hp Nat.lt_two_pow_self
    rw [sq L,pow_mul]
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_left h2 hl.ne')
  let f (e : Fin (d+2) → Fin (L+1)) : Fin (L^d) × Fin (L^2) :=
    (⟨value e % L^d, Nat.mod_lt _ (pow_pos hl _)⟩, ⟨_,bins e⟩)
  have hc : Fintype.card (Fin (L^d) × Fin (L^2)) <
      Fintype.card (Fin (d+2) → Fin (L+1)) := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  obtain ⟨e,g,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have neq : value e ≠ value g := by
    intro he
    apply hne
    funext i
    apply Fin.ext
    rw [← valuation e i,← valuation g i,he]
  have he : value e ≡ value g [MOD L^d] := congrArg (fun z : Fin (L^d) × Fin (L^2) => z.1.val) h
  have he' : Nat.log 2 (value e) = Nat.log 2 (value g) := congrArg (fun z : Fin (L^d) × Fin (L^2) => z.2.val) h
  rcases lt_or_gt_of_ne neq with hlt | hgt
  · exact ⟨_,_,value_pos e,hlt,same_bin (value_pos e) he',value_dvd e,value_dvd g,he⟩
  · exact ⟨_,_,value_pos g,hgt,same_bin (value_pos g) he'.symm,value_dvd g,value_dvd e,he.symm⟩

private theorem coprime_collision {k : ℕ} (hL : L = 2^k) (hp : base (d+2) ≤ L) :
    ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < 2*b ∧ b.Coprime c ∧ b ∣ base (d+2) ^ L ∧ c ∣ base (d+2) ^ L ∧
      L^d ∣ c-b := by
  have hl : 0 < L := by rw [hL]; positivity
  obtain ⟨x,y,hx,hxy,hyb,hxd,hyd,hmod⟩ := collision hl hp
  let g := x.gcd y
  let b := x/g
  let c := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gb : g*b=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have gc : g*c=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (gb.symm ▸ hx)
  have hbc : b < c := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rwa [gb,gc]
  have hg' : g ∣ base (d+2) ^ L := (Nat.gcd_dvd_left x y).trans hxd
  have hg0 : Nat.Coprime (L^d) g := by
    have hc : L.Coprime (base (d+2)) := by rw [hL]; exact (base_odd (d+2)).pow_left _
    exact Nat.Coprime.of_dvd_right hg' (hc.pow d L)
  have hcb : c < 2*b := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rwa [gc,mul_left_comm g 2,gb]
  refine ⟨b,c,hb,hbc,hcb,Nat.coprime_div_gcd_div_gcd hg,
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans hxd,
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans hyd,?_⟩
  apply (Nat.modEq_iff_dvd' hbc.le).mp
  apply Nat.ModEq.cancel_left_of_coprime (show (L^d).gcd g = 1 from hg0)
  rwa [gb,gc]

private theorem submul (r s : ℕ) : radical (r*s) ≤ radical r * radical s :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

/-- An elementary family with min(a,b) / rad(abc) ≥ L^d/(2P). -/
theorem balanced (hd : 0 < d) {k : ℕ} (hk : 0 < k) (hL : L = 2^k)
    (hp : base (d+2) ≤ L) :
    ∃ a b c : ℕ, 0 < a ∧ a < b ∧ a.Coprime b ∧ a+b=c ∧
      L^d < c ∧ c ≤ base (d+2) ^ L ∧
      L^d * radical (a*b*c) ≤ 2 * base (d+2) * a := by
  obtain ⟨b,c,hb,hbc,hcb,cop,hbd,hcd,hdv⟩ := coprime_collision hL hp
  let a := c-b
  have ha : 0 < a := Nat.sub_pos_of_lt hbc
  have hl : 0 < L := by rw [hL]; positivity
  have bp := base_pos (d+2)
  have hla : L^d ≤ a := Nat.le_of_dvd ha hdv
  have he : a+b=c := Nat.sub_add_cancel hbc.le
  refine ⟨a,b,c,ha,by unfold a; omega,(Nat.coprime_sub_self_left hbc.le).mpr cop.symm,he,
    by omega,Nat.le_of_dvd (by positivity) hcd,?_⟩
  have hr : radical (b*c) ≤ base (d+2) := by
    have h := radical_dvd_radical (Nat.mul_dvd_mul hbd hcd)
      (by positivity : base (d+2) ^ L * base (d+2) ^ L ≠ 0)
    rw [← pow_two, radical_pow _ (by decide : 2≠0), radical_pow _ hl.ne'] at h
    exact (Nat.le_of_dvd (Nat.radical_pos _) h).trans (Nat.radical_le_self_iff.mpr bp.ne')
  obtain ⟨t,ht⟩ := (show L^d ∣ a from hdv)
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ ha)
  have h2 : radical (L^d) = 2 := by
    rw [radical_pow _ hd.ne',hL,radical_pow _ hk.ne']
    exact radical_of_prime (Nat.prime_iff.mp Nat.prime_two)
  have hrad : radical a ≤ 2*t := by
    rw [ht]
    exact (submul _ _).trans (Nat.mul_le_mul h2.le (Nat.radical_le_self_iff.mpr ht0.ne'))
  calc
    _ ≤ L^d * ((2*t) * base (d+2)) := by
      rw [mul_assoc a]
      exact Nat.mul_le_mul_left _ ((submul _ _).trans (Nat.mul_le_mul hrad hr))
    _ = 2 * base (d+2) * a := by rw [ht]; ring

/-- A height-controlled family of counterexamples before taking logarithms. -/
theorem witnesses (hd : 0 < d) {k : ℕ} (hk : 0 < k) (hL : L = 2^k)
    (hP : base (d+2) ≤ L) :
    ∃ x y z, Family x y z ∧ L^d < H x y ∧
      H x y ≤ 48 * (base (d+2) ^ L)^8 ∧
      L^d * (R x y z * F (x^2) (y^2)) < 8 * base (d+2) * (H x y)^2 := by
  obtain ⟨a,b,c,ha,hab,cop,e,hl,hc,h'⟩ := balanced hd hk hL hP
  have hb := lt_trans ha hab
  have h := lt_of_le_of_lt h' (Nat.mul_lt_mul_of_pos_left (show a < c by omega)
    (by have := base_pos (d+2); positivity))
  obtain ⟨x,y,z,f,h₁,h₂,hlo,hhi⟩ := reverse ha hb cop e
  have hc8 : c ≤ c^8 := Nat.le_self_pow (by decide) _
  refine ⟨x,y,z,f,lt_of_lt_of_le hl (hc8.trans hlo),hhi.trans ?_,?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
  let r := radical (a*b*c)
  let D := R x y z * F (x^2) (y^2)
  have hr : 0 < r := Nat.radical_pos _
  have hp := base_pos (d+2)
  have hD : 0 < D := by
    have := f.pos
    unfold D F R
    positivity
  have hcross : c*D < 4*(H x y)^2*r := by
    apply Nat.lt_of_mul_lt_mul_left (a := R x y z)
    calc
      _ = c*R x y z * D := by ring
      _ < 2*x^2*r * D := Nat.mul_lt_mul_of_pos_right h₁ hD
      _ = (2*x^2*D) * r := by ring
      _ < 4*(H x y)^2*R x y z * r := Nat.mul_lt_mul_of_pos_right h₂ hr
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := r)
  calc
    _ = L^d * r * D := by unfold D; ring
    _ < 2*base (d+2)*c * D := Nat.mul_lt_mul_of_pos_right h hD
    _ = 2*base (d+2) * (c*D) := by ring
    _ < 2*base (d+2) * (4*(H x y)^2*r) := Nat.mul_lt_mul_of_pos_left hcross (by positivity)
    _ = _ := by ring

private theorem log_bound {A P : ℕ} (hA : 0 < A) (hP : 0 < P) (hL : 0 < L)
    (h : A ≤ 48*(P^L)^8) :
    Real.log (A:ℝ) ≤ (48+8*(P:ℝ))*(L:ℝ) := by
  have h1 : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  calc
    _ ≤ Real.log (48*((P:ℝ)^L)^8) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    _ = Real.log 48 + 8*((L:ℝ)*Real.log P) := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
      norm_num
    _ ≤ 48 + 8*((L:ℝ)*P) := by
      gcongr
      · exact Real.log_le_self (by norm_num)
      · exact Real.log_le_self hp.le
    _ ≤ _ := by linarith only [h1]

/-- Choose one scale for every height between L and 48(P^L)^8. -/
theorem parameters (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ d k L : ℕ, 0 < d ∧ 0 < k ∧ L = 2^k ∧ base (d+2) ≤ L ∧ N < L^d ∧
      ∀ A : ℕ, 0 < A → A ≤ 48*(base (d+2)^L)^8 →
        8*(base (d+2):ℝ)*B*Real.log (A:ℝ)^α < (L:ℝ)^d := by
  let j := ⌈α⌉₊
  let d := j+1
  let P := base (d+2)
  let C : ℝ := 48+8*(P:ℝ)
  obtain ⟨b,hb⟩ := exists_nat_gt (8*(P:ℝ)*B*C^j)
  let k := N+b+P+1
  let L := 2^k
  have hk : 0 < k := Nat.succ_pos _
  have hp : 0 < P := base_pos _
  have hl : 0 < L := pow_pos (by decide) k
  have hkl : k < L := Nat.lt_two_pow_self
  have hd : 0 < d := Nat.succ_pos _
  have hnl : N < L := by unfold k at hkl; omega
  refine ⟨d,k,L,hd,hk,rfl,show P ≤ L from by unfold k at hkl; omega,
    lt_of_lt_of_le hnl (Nat.le_self_pow hd.ne' _),?_⟩
  intro A hpos hup
  have hlog : Real.log (A:ℝ) ≤ C*L := log_bound hpos hp hl hup
  have h1 : (1:ℝ) ≤ C*L := by
    have hc : 1 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) P]
    exact one_le_mul_of_one_le_of_one_le hc (by exact_mod_cast hl)
  have hpow : Real.log (A : ℝ)^α ≤ (C*L)^j := by
    calc
      _ ≤ (C*L)^α := Real.rpow_le_rpow
        (Real.log_nonneg (by exact_mod_cast hpos)) hlog hα
      _ ≤ (C*L)^(j:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have hco : 8*(P:ℝ)*B*C^j < L := by
    apply hb.trans
    exact_mod_cast (show b < L from by unfold k at hkl; omega)
  calc
    _ ≤ 8*(P:ℝ)*B*(C*L)^j := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (8*(P:ℝ)*B*C^j) * (L:ℝ)^j := by rw [mul_pow]; ring
    _ < (L:ℝ) * (L:ℝ)^j := mul_lt_mul_of_pos_right hco (by positivity)
    _ = (L:ℝ)^d := by unfold d; rw [pow_succ']

/-- Use a common integer comparison for all logarithmic powers. -/
theorem log_comparison {A D K P d L : ℕ} {α B : ℝ}
    (hD : 0 < D) (hs : 8*(P:ℝ)*B*Real.log (A:ℝ)^α < (L:ℝ)^d)
    (ht : L^d*D ≤ 8*P*K) :
    B * Real.log (A:ℝ)^α * (D:ℝ) < (K:ℝ) := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 8*P by positivity)
  calc
    _ = (8*(P:ℝ)*B*Real.log (A:ℝ)^α) * (D:ℝ) := by ring
    _ < (L:ℝ)^d * (D:ℝ) := mul_lt_mul_of_pos_right hs (by positivity)
    _ ≤ _ := by exact_mod_cast ht

/-- Proposition 2, for every real logarithmic power and every constant.
The height can exceed any prescribed threshold N. -/
theorem all_log_powers (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ x y z, Family x y z ∧ N < H x y ∧
      B * Real.log (H x y : ℝ)^α * ((R x y z * F (x^2) (y^2) : ℕ) : ℝ) < (H x y : ℝ)^2 := by
  obtain ⟨d,k,L,hd,hk,hL,hP,hN,hs⟩ := parameters α B hα hB N
  obtain ⟨x,y,z,f,hlo,hhi,h⟩ := witnesses hd hk hL hP
  have hn := lt_trans hN hlo
  have hD : 0 < R x y z * F (x^2) (y^2) := by
    have := f.pos
    unfold F R
    positivity
  refine ⟨x,y,z,f,hn,?_⟩
  simpa only [Nat.cast_pow] using
    log_comparison hD (hs _ (by omega) hhi) h.le

/-- All intermediate denominators inherit the same counterexamples. -/
theorem all_denominators (D : ℕ → ℕ → ℕ → ℝ)
    (hi : ∀ X Y Z, Family X Y Z → D X Y Z ≤ upper X Y Z)
    (α B : ℝ) (hα : 0 ≤ α) (hB : 0 < B) (N : ℕ) :
    ∃ x y z, Family x y z ∧ N < H x y ∧
      B * Real.log (H x y : ℝ)^α * D x y z < (H x y : ℝ)^2 := by
  obtain ⟨x,y,z,f,hn,h⟩ := all_log_powers α B hα hB N
  refine ⟨x,y,z,f,hn,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi x y z f) ?_) h⟩
  exact mul_nonneg hB.le (Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ H x y by omega))) _)

end
end TriangleArticle.Endpoint

#print axioms TriangleArticle.Endpoint.balanced
#print axioms TriangleArticle.Endpoint.witnesses
#print axioms TriangleArticle.Endpoint.parameters
#print axioms TriangleArticle.Endpoint.all_log_powers
#print axioms TriangleArticle.Endpoint.all_denominators
