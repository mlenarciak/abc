module

public import QuadCredit
public import QuadPartition
public import QuadFees
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

@[expose] public section

def grid' (p s D : ℕ) (θ L : ℝ) :=
  (Iic (box s D)).filter fun x => weight (energy' p θ) x ≤ L

def rowGrid (p s D : ℕ) (θ L : ℝ) (n : ℕ) :=
  (Iic (box s D)).filter fun x => weight (grade p θ n) x ≤ L

def postGrid (p s D : ℕ) (θ L : ℝ) :=
  (Iic (box s D)).filter fun x => weight (after p θ) x ≤ L

lemma row_zero (p s D : ℕ) (θ L : ℝ) :
    rowGrid p s D θ L 0 = grid' p s D θ L := by simp [rowGrid,grade,grid']

lemma row_succ (p s D : ℕ) (θ L : ℝ) (n : ℕ) :
    rowGrid p s D θ L (n+1) = postGrid p s D θ L := by simp [rowGrid,grade,postGrid]

def net (p D : ℕ) (α E R θ : ℝ) (x : Exps s) :=
  credit p D E R θ x - put α D (weight (xWt p) x)

def outlay (p s D : ℕ) (θ L : ℝ) (δ F : ℕ → ℝ) (G : Exps s → ℝ) : ℝ :=
  ∑ n ∈ range (depth s), ∑ x ∈ postGrid p s D θ (L - δ n), F n * G x

structure Reserve (s p D : ℕ) (E R t α θ L : ℝ) : Prop where
  cutoff : L ≤ s*(D:ℝ)
  gain : outlay p s D θ L (weakShift D α t θ) (weakFee D t) (fun _ => 1) +
    outlay p s D θ L (strongShift D E) strongFee (fun x => weight (xWt p) x) <
    ∑ x ∈ grid' p s D θ L, net p D α E R θ x

end

private lemma spread (F δ : ℕ → ℝ) (G : Exps s → ℝ) :
    ∑ y ∈ range (depth s) ×ˢ Iic (box s D),
      exp (-((weight (after p θ) y.2 + δ y.1)/R)) * (-(F y.1 * G y.2)) =
    -((∑ x ∈ Iic (box s D), mass (after p θ) R x * G x) *
      ∑ n ∈ range (depth s), exp (-(δ n/R)) * F n) := by
  rw [sum_product,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [add_div,neg_add,exp_add,mass]
  ring

private lemma restrict_outlay (F δ : ℕ → ℝ) (G : Exps s → ℝ) (L : ℝ) :
    ∑ y ∈ range (depth s) ×ˢ Iic (box s D),
      (if weight (after p θ) y.2 + δ y.1 ≤ L then -(F y.1 * G y.2) else 0) =
    -outlay p s D θ L δ F G := by
  rw [sum_product,outlay,← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [postGrid,← sum_neg_distrib, sum_filter, le_sub_iff_add_le]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

private lemma outlay_mono {F δ : ℕ → ℝ} {G : Exps s → ℝ} (h : ∀ n x, 0 ≤ F n * G x) {L L' : ℝ} (hl : L ≤ L') :
    outlay p s D θ L δ F G ≤ outlay p s D θ L' δ F G := by
  refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => h _ _)
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
    (mem_filter.mp hx).2.trans (sub_le_sub hl le_rfl)⟩

private lemma energy_le (hθ : 0 ≤ θ) (x : Exps s) :
    weight (energy' p θ) x ≤ s * weight (wt p) x := by
  refine le_trans ?_ (weight_energy_le x)
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (rate_le hθ _) (Count.wt_nonneg _)

public lemma x_nonneg (p : ℕ) (x : Exps s) : 0 ≤ weight (xWt p) x := by
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by
    simp only [xWt];split; exact Witt.wt_nonneg p i; exact le_rfl)

public lemma credit_large (hp : 0 < p) (h : Params s p D k R E m t α θ) {x : Exps s}
    (hdeg : D < weight (wt p) x) : credit p D E R θ x ≤ 0 := by
  have hw : weight (side p 0) x + weight (side p 1) x = weight (wt p) x := by
    rw [← weight_add]
    congr 2
    ext ⟨i,j⟩
    fin_cases i <;> simp [side]
  by_cases hu : 4*D ≤ 9 * weight (side p 0) x
  · exact credit_nonpos hp h 0 hu
  · exact credit_nonpos hp h 1 (by linarith only [hdeg,hw,hu,(Nat.cast_nonneg D : (0:ℝ) ≤ D)])

public theorem reserve (hp : 0 < p) (h : Params s p D k R E m t α θ) :
    ∃ L, Reserve s p D E R t α θ L := by
  let box' := Iic (box s D)
  let N := range (depth s) ×ˢ box'
  let evt := box'.disjSum (N.disjSum N)
  let w (x : Exps s) := weight (energy' p θ) x
  let w' (x : Exps s) := weight (after p θ) x
  let a := weakShift D α t θ
  let b := strongShift D E
  let f := weakFee D t
  let g := strongFee
  let j (_ : Exps s) : ℝ := 1
  let r (x : Exps s) := weight (xWt p) x
  let c := net (s:=s) p D α E R θ
  let v : Exps s ⊕ ℕ × Exps s ⊕ ℕ × Exps s → ℝ :=
    Sum.elim w (Sum.elim (fun y => w' y.2 + a y.1) (fun y => w' y.2 + b y.1))
  let C : Exps s ⊕ ℕ × Exps s ⊕ ℕ × Exps s → ℝ :=
    Sum.elim c (Sum.elim (fun y => -(f y.1 * j y.2)) (fun y => -(g y.1 * r y.2)))
  let P := ∑ x ∈ box', mass (energy' p θ) R x
  let Q := ∑ x ∈ box', mass (after p θ) R x
  have Qpos : 0 < Q := sum_pos (fun _ _ => exp_pos _) ⟨_,mem_Iic.mpr le_rfl⟩
  have PQ : (s:ℝ)*k*Q ≤ 44*P := partition_bound hp h
  have Ppos : 0 < P := sum_pos (fun _ _ => exp_pos _) ⟨_,mem_Iic.mpr le_rfl⟩

  let Q' := ∑ x ∈ box', mass (after p θ) R x * r x
  have Qnpos : 0 ≤ Q' := sum_nonneg fun x _ => mul_nonneg (exp_pos _).le (x_nonneg p x)
  have hQP : Q' ≤ Q*D := after_mean hp h
  have hw : Q*(9*(k:ℝ)*D/1250) ≤ P*(396*E/1250) := by
    rw [← h.hEm,← h.heq]
    linarith only [mul_le_mul_of_nonneg_right PQ h.Epos.le]
  have hw' : Q'*((k:ℝ)/32768) ≤ P*(44*E/32768) := by
    refine le_trans (mul_le_mul_of_nonneg_right hQP (by positivity)) ?_
    rw [← h.hEm,← h.heq]
    linarith only [mul_le_mul_of_nonneg_right PQ h.Epos.le]
  have hm : 0 < ∑ y ∈ evt, exp (-(v y/R))*C y := by
    simp only [evt,v,C,sum_disjSum,Sum.elim_inl,Sum.elim_inr,N,box',w,w',spread]
    simp only [j,mul_one]
    change 0 < ∑ x ∈ box', mass (energy' p θ) R x * c x +
      (-(Q*∑ n ∈ range (depth s), exp (-(a n/R))*f n) +
       -(Q'*∑ n ∈ range (depth s), exp (-(b n/R))*g n))
    have h₁ : P * (7*E/20) ≤ ∑ x ∈ box', mass (energy' p θ) R x * credit p D E R θ x := by
      rw [show P = _ from rfl, sum_mul]
      exact credit_mean hp h
    have h₂ := put_bound hp h
    rw [← sum_mul] at h₂
    dsimp only [box',c,net,P,Q,Q',a,f,b,g] at *
    simp only [mul_sub,sum_sub_distrib]
    linarith only [h₁,h₂,mul_pos Ppos h.Epos,
      hw,hw',
      mul_le_mul_of_nonneg_left (weak_estimate h) Qpos.le,
      mul_le_mul_of_nonneg_left (strong_estimate h) Qnpos]
  obtain ⟨y,_,hy⟩ := Tilt.exists_slice evt C (fun z => exp (-(v z/R)))
    (fun _ _ => (exp_pos _).le) hm
  let L := v y
  have hz : 0 < ∑ z ∈ evt with v z ≤ L, C z := by
    simpa only [exp_le_exp,neg_le_neg_iff,div_le_div_iff_of_pos_right h.hR] using hy
  simp only [evt,v,C,sum_filter,sum_disjSum,Sum.elim_inl,Sum.elim_inr,N,box',w,w'] at hz
  erw [restrict_outlay f a j,restrict_outlay g b r] at hz
  have hL : outlay p s D θ L a f j + outlay p s D θ L b g r <
      ∑ x ∈ grid' p s D θ L, c x := by
    rw [grid',sum_filter,← sub_pos,sub_eq_add_neg,neg_add]
    exact hz
  let L' := min L (s*(D:ℝ))
  have hl : L' ≤ L := min_le_left ..
  refine ⟨L',min_le_right ..,lt_of_le_of_lt (add_le_add (outlay_mono ?_ hl)
    (outlay_mono ?_ hl)) (hL.trans_le ?_)⟩
  · intro n x
    rw [mul_one]
    unfold weakFee
    have := h.tpos
    split <;> positivity
  · intro n x
    exact mul_nonneg (by unfold strongFee; positivity) (x_nonneg p x)
  · refine sum_le_sum_of_subset_of_nonpos ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hl⟩
    · intro x hx hnot
      have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2
          ((energy_le (by linarith only [h.hθ]) x).trans
            (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)

      exact sub_nonpos.mpr ((credit_large hp h hdeg).trans (le_max_right ..))

end ABCHeight.Quad
