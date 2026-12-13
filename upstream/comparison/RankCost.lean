module

/- Lower height from a small displacement rank.
   The expansion by subsets of rows follows the determinant argument in
   OpenAI's openai/math, 0a7d702, Apache-2.0, Transcendence/Modularity/
   Classicality/CriterionDet.lean. This real version uses absolute row
   sums, avoiding any dependence on the dimension in the final bound. -/

public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Floor.Semifield

noncomputable section

namespace ABCHeight.Displacement

open Matrix Real Finset OAI.NumberTheory.Transcendence.MatrixApprox

variable {I : Type} [Fintype I] [DecidableEq I] {A B U V : Matrix I I ℝ}
  {h c d r ε : ℝ}

@[expose] public def Bounded (A : Matrix I I ℝ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |A i j| ≤ exp h

omit [DecidableEq I] in
public theorem Bounded.mono (a : Bounded A h) (hc : h ≤ c) : Bounded A c :=
  fun i => (a i).trans (exp_le_exp.mpr hc)

omit [DecidableEq I] in
public theorem Bounded.mul (a : Bounded A h) (b : Bounded B c) : Bounded (A * B) (h+c) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, |A i k * B k j| :=
      sum_le_sum fun j _ => by rw [Matrix.mul_apply]; exact abs_sum_le_sum_abs ..
    _ ≤ ∑ k, |A i k| * exp c := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      simp only [abs_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul, exp_add]; exact mul_le_mul_of_nonneg_right (a _) (exp_pos _).le

private theorem abs_det_le (A : Matrix I I ℝ) :
    |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  let f (z : I → I) := ∏ i, |A i (z i)|
  let g (σ : Equiv.Perm I) : I → I := fun i => σ i
  have inj : Function.Injective g := fun α β h => Equiv.ext (fun j => congrFun h j)
  rw [← det_transpose,det_apply',Fintype.prod_sum (fun i j => |A i j|)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm I, f (g σ) := by
      refine sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
        simp [e,f,g,Finset.abs_prod]
    _ = ∑ z ∈ univ.image g, f z := (sum_image inj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => prod_nonneg fun _ _ => abs_nonneg _)

/-- A matrix which is small up to a low-rank perturbation pays for its
determinant on the unperturbed rows, with two constant logarithmic losses. -/
public theorem rank_cost (keep : 1 ≤ |A.det|) (a : Bounded A h)
    (b : Bounded B (h-d)) (small : LowRank r (A-B)) (hd : 0 ≤ d) (hr : r ≤ Fintype.card I) :
    (Fintype.card I - r) * d ≤ (Fintype.card I:ℝ) * (h+2) := by
  let R := A-B
  let M (s : Finset I) := of (s.piecewise R.row B.row)
  have bd (i : I) : ∑ j, |R i j| ≤ exp (h+1) := by
    refine le_trans (sum_le_sum fun j _ => abs_sub (A i j) (B i j)) ?_
    have hb := b.mono (sub_le_self h hd) i
    rw [sum_add_distrib, exp_add]
    linarith only [a i,hb,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos h).le]
  have subdet (s : Finset I) :
      |(M s).det| ≤ exp (Fintype.card I*(h-d)+r*(1+d)) := by
    by_cases hz : (M s).det = 0
    · rw [hz,abs_zero]; exact (exp_pos _).le
    have li : LinearIndependent ℝ (R.submatrix ((↑) : s → I) id).row := by
      convert! (linearIndependent_rows_of_det_ne_zero hz).comp _
        (Subtype.val_injective (p := fun i => i ∈ s)) using 1
      ext i
      change _ = s.piecewise R.row B.row i.val _
      rw [Finset.piecewise_eq_of_mem _ _ _ i.property]
      rfl
    have hs : s.card ≤ R.rank := by
      rw [← Fintype.card_coe, linearIndependent_iff_card_eq_finrank_span.mp li, Set.finrank,
        ← rank_eq_finrank_span_row]
      exact rank_submatrix_le ..
    have sr : (s.card:ℝ) ≤ r := (Nat.cast_le.mpr hs).trans small
    calc
      _ ≤ ∏ i, ∑ j, |M s i j| := abs_det_le _
      _ ≤ ∏ i, exp ((h-d) + if i ∈ s then 1+d else 0) := by
        refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) fun i _ => ?_
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi, show h-d+(1+d)=h+1 by ring]
          simp only [M,of_apply,piecewise_eq_of_mem _ _ _ hi]
          exact bd i
        · rw [ite_eq_right hi, add_zero]
          simp only [M,of_apply,piecewise_eq_of_notMem _ _ _ hi]
          exact b i
      _ ≤ _ := by
        rw [← Real.exp_sum, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
          card_univ,nsmul_eq_mul,nsmul_eq_mul,exp_le_exp]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right sr (by positivity))
  have de : A.det = ∑ s, (M s).det := by
    conv => lhs; rw [show A = R+B by unfold R; abel]
    exact detRowAlternating.toMultilinearMap.map_add_univ R.row B.row
  have hc : 1 ≤ exp (Fintype.card I + (Fintype.card I*(h-d)+r*(1+d))) := by
    rw [de] at keep
    refine (keep.trans (abs_sum_le_sum_abs ..)).trans
      ((sum_le_sum fun s _ => subdet s).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow,
      Nat.cast_ofNat, exp_add (Fintype.card I)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have hn := pow_le_pow_left₀ (by norm_num) h2 (Fintype.card I)
    rwa [← exp_nat_mul,mul_one] at hn
  linarith only [one_le_exp_iff.mp hc,hr]



/- Iterate a rank perturbation while controlling the absolute row sums. -/
omit [DecidableEq I] in
private theorem iterate {b : ℝ} (a : Bounded A h) (ub : Bounded U b)
    (vc : Bounded V c) (gap : b+c ≤ -d)
    (small : LowRank r (A - U*A*V)) (L : ℕ) :
    ∃ B, LowRank (L*r) (A-B) ∧ Bounded B (h-L*d) := by
  induction L with
  | zero =>
    refine ⟨A,?_,?_⟩
    · rw [Nat.cast_zero,zero_mul,sub_self]; exact LowRank.zero
    · simpa only [Nat.cast_zero,zero_mul,sub_zero] using a
  | succ L ih =>
    obtain ⟨B,hb,bd⟩ := ih
    refine ⟨U*B*V,?_,((ub.mul bd).mul vc).mono ?_⟩
    · have h' := (hb.mul_left U).mul_right V
      rw [Matrix.mul_sub,Matrix.sub_mul] at h'
      have hs := small.add h'
      rw [sub_add_sub_cancel] at hs
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact hs
    · rw [Nat.cast_succ]
      linarith only [gap]

/-- A rank-ε displacement cannot contract at rate d unless the matrix
has row log-height at least d/(8ε)−2. -/
public theorem rank_displacement [Nonempty I] {b : ℝ}
    (keep : 1 ≤ |A.det|) (a : Bounded A h) (ub : Bounded U b)
    (vc : Bounded V c) (gap : b+c ≤ -d)
    (small : LowRank (ε * Fintype.card I) (A - U*A*V))
    (hd : 0 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/4) :
    d ≤ 8*ε*(h+2) := by
  let L := ⌊1/(2*ε)⌋₊
  have high : (L:ℝ)*ε ≤ 1/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*ε)).mp
      (Nat.floor_le (by positivity : 0 ≤ 1/(2*ε)))
    unfold L
    linarith only [this]
  have low : 1/4 ≤ (L:ℝ)*ε := by
    have := (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp
      (Nat.lt_floor_add_one (1/(2*ε)))
    unfold L
    linarith only [this,he']
  obtain ⟨B,hsmall,hbd⟩ := iterate a ub vc gap small L
  have hn : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : L*(ε*Fintype.card I) ≤ (Fintype.card I:ℝ)/2 := by
    linarith only [mul_le_mul_of_nonneg_right high hn.le]
  have hcost := rank_cost keep a hbd hsmall (by positivity) (by linarith only [hr,hn])
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left hcost he.le,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ (L:ℝ)*d*ε by positivity),
    mul_le_mul_of_nonneg_right low (show 0 ≤ (Fintype.card I:ℝ)*d by positivity)]

#print axioms rank_displacement
/-- Retaining at least half the rows suffices. Here B may be obtained
from A by putting zeros on at most half the rows. A rank bound on A−B
is enough and covers other approximations with the same bound. -/
public theorem projected_displacement [Nonempty I] {b : ℝ}
    (keep : 1 ≤ |A.det|) (a : Bounded A h) (ab : Bounded B h)
    (half : LowRank ((Fintype.card I:ℝ)/2) (A-B))
    (ub : Bounded U b) (vc : Bounded V c) (gap : b+c ≤ -d)
    (small : LowRank (ε * Fintype.card I) (B - U*B*V))
    (hd : 0 ≤ d) (he : 0 < ε) (he' : ε ≤ 1/8) :
    d ≤ 32*ε*(h+2) := by
  let L := ⌊1/(4*ε)⌋₊
  have high : (L:ℝ)*ε ≤ 1/4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4*ε)).mp
      (Nat.floor_le (by positivity : 0 ≤ 1/(4*ε)))
    unfold L
    linarith only [this]
  have low : 1/8 ≤ (L:ℝ)*ε := by
    have := (div_lt_iff₀ (by positivity : 0 < 4*ε)).mp
      (Nat.lt_floor_add_one (1/(4*ε)))
    unfold L
    linarith only [this,he']
  obtain ⟨C,hsmall,hbd⟩ := iterate ab ub vc gap small L
  have hn : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : L*(ε*Fintype.card I) ≤ (Fintype.card I:ℝ)/4 := by
    linarith only [mul_le_mul_of_nonneg_right high hn.le]
  have hs := half.add hsmall
  rw [sub_add_sub_cancel] at hs
  have hcost := rank_cost keep a hbd hs (by positivity) (by linarith only [hr,hn])
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left hcost he.le,
    mul_le_mul_of_nonneg_right hr (show 0 ≤ (L:ℝ)*d*ε by positivity),
    mul_le_mul_of_nonneg_right low (show 0 ≤ (Fintype.card I:ℝ)*d by positivity)]

#print axioms projected_displacement

end ABCHeight.Displacement
