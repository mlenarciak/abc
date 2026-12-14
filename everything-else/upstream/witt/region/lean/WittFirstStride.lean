import WittFlagReverse

/-!
# A gap before the next opposite weight

A coordinate t has opposite leading weight (t+1)p^t. In its reversal
the next possible terms are separated by p^t. Raising to a p-power
scales the gap by the same p-power, including in characteristic two.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {a b d D : ℕ} {P Q : MP k}

def ReversalGap (p W D : ℕ) (Q : MP k) : Prop :=
  ∀ v : ℕ → k, ∃ E : Polynomial k, X^D ∣ E-C ((-v 0)^W) ∧
    ∀ t : k, t ≠ 0 → E.eval t =
      t^W * MvPolynomial.eval (fun j => t⁻¹^(p^j)*v j) Q

omit [Fact p.Prime] [CharP k p] in
lemma ReversalGap.of_le (H : ReversalGap p a D P) (hd : d ≤ D) :
    ReversalGap p a d P := by
  intro v
  obtain ⟨E,hE,he⟩ := H v
  exact ⟨E,(pow_dvd_pow _ hd).trans hE,he⟩

omit [Fact p.Prime] [CharP k p] in
lemma ReversalGap.mul (H : ReversalGap p a D P) (G : ReversalGap p b D Q) :
    ReversalGap p (a+b) D (P*Q) := by
  intro v
  obtain ⟨E,hE,he⟩ := H v
  obtain ⟨F,hF,hf⟩ := G v
  refine ⟨E*F,?_,?_⟩
  · rw [pow_add,map_mul]
    convert dvd_add (dvd_mul_of_dvd_left hE F) (dvd_mul_of_dvd_right hF (C ((-v 0)^a))) using 1
    ring
  · intro t ht
    rw [eval_mul,he t ht,hf t ht,pow_add,map_mul,mul_mul_mul_comm]

omit [Fact p.Prime] [CharP k p] in
lemma ReversalGap.pow (H : ReversalGap p a D P) (r : ℕ) :
    ReversalGap p (a*r) D (P^r) := by
  intro v
  obtain ⟨E,hE,he⟩ := H v
  refine ⟨E^r,?_,?_⟩
  · rw [pow_mul,map_pow]
    exact hE.trans (sub_dvd_pow_sub_pow ..)
  · intro t ht
    rw [eval_pow,he t ht,pow_mul,map_pow,mul_pow]

lemma ReversalGap.pow_char (H : ReversalGap p a D P) (r : ℕ) :
    ReversalGap p (a*p^r) (D*p^r) (P^(p^r)) := by
  intro v
  obtain ⟨E,hE,he⟩ := H v
  refine ⟨E^(p^r),?_,?_⟩
  · rw [pow_mul,pow_mul,map_pow,← sub_pow_char_pow]
    exact pow_dvd_pow_of_dvd hE _
  · intro t ht
    rw [eval_pow,he t ht,pow_mul,map_pow,mul_pow]

omit [Fact p.Prime] [CharP k p] in
lemma ReversalGap.cancel [Infinite k] (H : ReversalGap p a D P)
    (G : ReversalGap p a D Q) (hd : D ≤ a) :
    ∀ e ∈ (P-Q).support, wt p e ≤ a-D := by
  apply degree_by_reversal
  intro v
  obtain ⟨E,hE,he⟩ := H v
  obtain ⟨F,hF,hf⟩ := G v
  have hh : X^D ∣ E-F := by simpa only [sub_sub_sub_cancel_right] using dvd_sub hE hF
  obtain ⟨S,hS⟩ := hh
  refine ⟨S,?_⟩
  intro t ht
  apply mul_left_cancel₀ (pow_ne_zero D ht)
  rw [← show (E-F).eval t = t^D*S.eval t by rw [hS,eval_mul,eval_pow,eval_X],
    eval_sub,he _ ht,hf _ ht,map_sub,← mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le hd]

end ABCHeight.WittArc
