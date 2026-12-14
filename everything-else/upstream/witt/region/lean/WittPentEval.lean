import WittPentScale

/-!
# Changing the Witt sign without changing the costs

The second coordinate list will be the Witt negative of the actual
inverse coordinates. Truncation at four keeps the change finite.
-/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector Finset MvPolynomial
variable {k : Type*} [Field k] {p n m j : ℕ} {P Q : MP k}

lemma Box.agree (H : Box p n P) {v w : ℕ → k} (h : ∀ i < 4, v i = w i) :
    eval v P = eval w P := by
  have hc : cut4 v = cut4 w := by
    funext i
    unfold cut4
    split
    · exact h i ‹i < 4›
    · rfl
  rw [← H.at_cut v,hc,H.at_cut]

lemma Box.prod {ι : Type*} {s : Finset ι} {f : ι → MP k} {g : ι → ℕ}
    (h : ∀ i ∈ s, Box p (g i) (f i)) : Box p (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact Box.one _
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

def point (p : ℕ) (k : Type*) [Field k] : WittVector p (MP k) :=
  WittVector.mk p (fun j => if j < 4 then X j else 0)

lemma small_point (p : ℕ) (k : Type*) [Field k] : Small 1 (point p k) := by
  intro j
  rw [point,coeff_mk,one_mul]
  split
  · exact Box.var _ ‹j < 4›
  · exact Box.zero _ _

lemma drop_point_small (p : ℕ) (k : Type*) [Field k] :
    Small (p^2) (drop (drop (point p k))) := by
  simpa only [one_mul,sq] using (small_point p k).tail.tail

variable [Fact p.Prime] [CharP k p] [Infinite k]

def flipChart (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] : MP k →+* MP k :=
  eval₂Hom C (-(point p k)).coeff

lemma Box.flip (H : Box p n P) : Box p n (flipChart p k P) := by
  rw [as_sum P,map_sum]
  apply Box.sum
  intro e he
  rw [flipChart,eval₂Hom_monomial,Finsupp.prod]
  have h : Box p (wt p e) (∏ i ∈ e.support, (-(point p k)).coeff i ^ e i) := by
    apply Box.prod
    intro i _
    have hi := (small_point p k).neg i
    rw [one_mul] at hi
    exact hi.pow _
  exact ((Box.const p _).mul h).mono (by rw [zero_add]; exact (H e he).2)

lemma Cost.flip (H : Cost p n P) : Cost p n (flipChart p k P) := Box.flip H

omit [CharP k p] [Infinite k] in
lemma point_eval (v : ℕ → k) :
    readAt (point p k) v = WittVector.mk p (cut4 v) := by
  ext1 i
  rw [readAt,WittVector.map_coeff,point,coeff_mk,coeff_mk,cut4]
  split
  · exact eval_X _
  · exact map_zero _

omit [CharP k p] [Infinite k] in
lemma flip_eval (H : Box p n P) (V : WittVector p k) :
    eval V.coeff (flipChart p k P) = eval (-V).coeff P := by
  rw [flipChart,eval_comp]
  apply H.agree
  intro i hi
  have hv : truncate 4 (readAt (point p k) V.coeff) = truncate 4 V := by
    rw [point_eval]
    apply TruncatedWittVector.ext
    intro j
    exact show cut4 V.coeff j = V.coeff j from ite_eq_left j.isLt
  have he := congrArg Neg.neg hv
  rw [← map_neg,← map_neg,readAt,← map_neg] at he
  exact congrArg (fun U : TruncatedWittVector p 4 k => U.coeff ⟨i,hi⟩) he

end ABCHeight.WittArc.Pent
