module
public import ReverseLaw
import all MaximumLaw
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

def exchange (s : ℕ) : Equiv.Perm (Slot s) :=
  (Equiv.swap 0 1).prodCongr (Equiv.refl _)

def transpose (x : Exps s) : Exps s :=
  Finsupp.equivMapDomain (exchange s) x

lemma trans_trans (x : Exps s) : transpose (transpose x) = x := by
  ext ⟨i,j⟩
  simp [transpose,Finsupp.equivMapDomain_apply,exchange]

lemma in_box {x : Exps s} (hx : x ∈ Iic (box s D)) :
    transpose x ∈ Iic (box s D) := by
  refine mem_Iic.mpr fun i => ?_
  have h := mem_Iic.mp hx ((exchange s).symm i)
  rcases i with ⟨k,j⟩
  simpa [transpose,Finsupp.equivMapDomain_apply,box_apply,exchange] using h

lemma trans_weight (x : Exps s) (w : Slot s → ℝ) :
    weight w (transpose x) = ∑ i : Slot s, (x i:ℝ)*w (exchange s i) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  rw [← Equiv.sum_comp (exchange s)]
  simp [transpose,Finsupp.equivMapDomain_apply]

lemma trans_energy (x : Exps s) : weight (energy p) (transpose x) = weight (energy p) x := by
  rw [trans_weight,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [exchange,energy,wt]

lemma trans_total (x : Exps s) : weight (wt p) (transpose x) = weight (wt p) x := by
  rw [trans_weight,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [exchange,wt]

lemma trans_x (x : Exps s) :
    weight (xWt p) (transpose x) = weight (wt p) x - weight (xWt p) x := by
  rw [trans_weight,Finsupp.weight_apply,Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases i with ⟨j,l⟩
  have hj : j=0 ∨ j=1 := by omega
  rcases hj with rfl|rfl <;> simp [exchange,xWt,wt]

public lemma swap_bound (f : ℝ → ℝ → ℝ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * f (weight (xWt p) x) (weight (wt p) x) =
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      f (weight (wt p) x-weight (xWt p) x) (weight (wt p) x) := by
  refine sum_bij' (fun x _ => transpose x) (fun x _ => transpose x)
    (fun x => in_box) (fun x => in_box) (fun x _ => trans_trans x) (fun x _ => trans_trans x) ?_
  intro x _
  rw [trans_total,trans_x,sub_sub_cancel,mass,mass,trans_energy]

abbrev Law := (ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ

def splice (x y : Exps s) : Exps s := Finsupp.equivFunOnFinite.symm
  (fun i => if i.1 = 0 then x i else y i)

@[simp] lemma splice_apply (x y : Exps s) (i : Slot s) :
    splice x y i = if i.1=0 then x i else y i := by simp [splice]

@[simp] lemma splice_twice (x y : Exps s) : splice (splice x y) (splice y x) = x := by
  ext i
  simp only [splice_apply]
  split <;> simp_all

lemma splice_mem {x y : Exps s} (hx : x ∈ Iic (box s D)) (hy : y ∈ Iic (box s D)) :
    splice x y ∈ Iic (box s D) := by
  refine mem_Iic.mpr fun i => ?_
  rw [splice_apply]
  split
  · exact mem_Iic.mp hx i
  · exact mem_Iic.mp hy i

lemma splice_sum (x y : Exps s) : splice x y + splice y x = x+y := by
  ext i
  simp only [Finsupp.add_apply,splice_apply]
  split <;> simp [add_comm]

lemma mass_splice (x y : Exps s) :
    mass (energy p) R (splice x y)*mass (energy p) R (splice y x) =
    mass (energy p) R x*mass (energy p) R y := by
  unfold mass
  rw [← exp_add,← exp_add,← neg_add,← neg_add,← add_div,← add_div,
      ← map_add, ← map_add, splice_sum]

def X (p D : ℕ) (R : ℝ) (x : Exps s) := (weight (xWt p) x - D/2) / R
def Y (p D : ℕ) (R : ℝ) (x : Exps s) := (weight (wt p) x - weight (xWt p) x - D/2) / R

@[simp] lemma X_splice (x y : Exps s) : X p D R (splice x y) = X p D R x := by
  unfold X
  congr 2
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.1 = 0 <;> simp [splice_apply,xWt,h]

@[simp] lemma Y_splice (x y : Exps s) : Y p D R (splice x y) = Y p D R y := by
  unfold Y
  congr 2
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.1 = 0 <;> simp [splice_apply,xWt,h]

def total (p s D : ℕ) (R : ℝ) :=
  ∑ x ∈ Iic (box s D), mass (energy p) R x

lemma total_pos : 0 < total p s D R :=
  sum_pos (fun _ _ => exp_pos _) ⟨_,mem_Iic.mpr le_rfl⟩

def avg (p s D : ℕ) (R : ℝ) : Law where
  toFun f := (∑ x ∈ Iic (box s D), mass (energy p) R x * f (X p D R x) (Y p D R x)) /
    total p s D R
  map_add' f g := by simp [mul_add,sum_add_distrib,add_div]
  map_smul' t f := by
    simp only [RingHom.id_apply,smul_eq_mul,Pi.smul_apply]
    rw [← mul_div_assoc,mul_sum]
    simp only [mul_left_comm t]

lemma avg_eq (f : ℝ → ℝ → ℝ) :
    avg p s D R f = (∑ x ∈ Iic (box s D), mass (energy p) R x * f (X p D R x) (Y p D R x)) /
    total p s D R := rfl

lemma avg_const (c : ℝ) : avg p s D R (fun _ _ => c) = c := by
  rw [avg_eq,← sum_mul,div_eq_iff total_pos.ne']
  exact mul_comm _ _

lemma avg_mono {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    avg p s D R f ≤ avg p s D R g := by
  rw [avg_eq,avg_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left
    (h _ _) (exp_pos _).le)) total_pos.le

lemma avg_swap (f : ℝ → ℝ → ℝ) :
    avg p s D R f = avg p s D R (fun x y => f y x) := by
  rw [avg_eq,avg_eq]
  congr 1
  simpa only [X,Y,sub_sub_cancel] using swap_bound (s:=s) (p:=p) (D:=D) (R:=R)
    (fun u v => f ((u-D/2)/R) ((v-u-D/2)/R))

lemma avg_independent (f g : ℝ → ℝ) :
    avg p s D R (fun x y => f x * g y) =
      avg p s D R (fun x _ => f x) * avg p s D R (fun x _ => g x) := by
  rw [avg_swap (fun x _ => g x),avg_eq,avg_eq,avg_eq,div_mul_div_comm]
  apply (div_eq_div_iff total_pos.ne' (mul_pos total_pos total_pos).ne').mpr
  rw [← mul_assoc]
  congr 1
  let Z := Iic (box s D)
  let μx := fun x : Exps s => mass (energy p) R x
  rw [total,sum_mul_sum,sum_mul_sum]
  rw [← sum_product', ← sum_product']
  refine sum_bij' (fun z _ => (splice z.1 z.2,splice z.2 z.1))
    (fun z _ => (splice z.1 z.2,splice z.2 z.1)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨splice_mem hu hv,splice_mem hv hu⟩
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨splice_mem hu hv,splice_mem hv hu⟩
  · intros; simp
  · intros; simp
  · intro z _
    simp only [X_splice,Y_splice]
    linarith only [congrArg (fun w : ℝ => w * (f (X p D R z.1) * g (Y p D R z.1)))
      (mass_splice (p:=p) (R:=R) z.1 z.2)]

def hit (v x : ℝ) : ℝ := if v ≤ x then 1 else 0

def miss (v x : ℝ) : ℝ := 1 - hit v x

structure Good (P : Law) : Prop where
  const (c : ℝ) : P (fun _ _ => c) = c
  mono {f g : ℝ → ℝ → ℝ} (h : ∀ x y, f x y ≤ g x y) : P f ≤ P g
  swap (f : ℝ → ℝ → ℝ) : P f = P (fun x y => f y x)
  indep (f g : ℝ → ℝ) : P (fun x y => f x * g y) = P (fun x _ => f x) * P (fun x _ => g x)
  low (v : ℝ) (hv : -1.09 ≤ v) (hv' : v ≤ 5) : 0.0555 * exp (-v) ≤ P (fun x _ => hit v x)
  high (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 8) :
    0.0202 * exp (-u) ≤ P (fun x _ => hit (1.09+u) x)
  upper (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1.6) :
    1-0.184*exp u ≤ P (fun x _ => miss (-1.09-u) x)

#print axioms avg_independent
end OAI.NumberTheory.ABC.Count.Joint
