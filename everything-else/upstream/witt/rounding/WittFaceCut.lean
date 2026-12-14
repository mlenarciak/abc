import WittFlagRounded
import WittFlagFace

/-! # Normalizing the endpoint polynomial on a face -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {a b l H D s : ℕ}

lemma unit_degree (a : ℕ) :
    ((1+X^p)^a : Polynomial k).natDegree = p*a := by
  simpa only [pow_zero,one_mul,zero_add] using endFactor_degree (p := p) k 0 a

lemma unit_nonzero (a : ℕ) :
    ((1+X^p)^a : Polynomial k) ≠ 0 := by
  apply pow_ne_zero
  have hp := (Fact.out : p.Prime).pos
  intro he
  have hc := unit_degree (k := k) (p := p) 1
  rw [he,pow_one,natDegree_zero,mul_one] at hc
  omega

def facePiece (p a s : ℕ) (c : k) : Polynomial k :=
  X^(p*s) * (C c * (1+X^p)^(a-s))

lemma facePiece_degree (c : k) (hs : s ≤ a) : (facePiece p a s c).natDegree ≤ p*a := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  apply (Nat.add_le_add_left (natDegree_C_mul_le _ _) _).trans
  rw [unit_degree,← mul_add,Nat.add_sub_of_le hs]

omit [Fact p.Prime] in
lemma facePiece_rescale (c : k) (hs : s ≤ a) (ha : a ≤ H) :
    facePiece p H s c = (1+X^p)^(H-a) * facePiece p a s c := by
  have he : H-s = (H-a)+(a-s) := by omega
  unfold facePiece
  rw [he,pow_add]
  ring

variable {N i : ℕ} {d : Exp} {I : Finset ℕ} {f : ℕ → MP k}

def deltaFace (d : Exp) (u : EndTerm) := d 0 - u.2 0

lemma Leading.face_index (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) :
    u.1 = i+p*deltaFace d u ∧ u.2 0 = d 0-deltaFace d u := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨hle,_,he⟩ := hl.endFace_data hu
  rw [Index,end_wt_split,mul_add,← add_assoc] at he
  have he' := Nat.add_right_cancel he
  have hle' : u.2 0 ≤ d 0 := Nat.le_of_mul_le_mul_left (by omega : p*(u.2 0) ≤ p*(d 0)) hp
  unfold deltaFace
  rw [Nat.mul_sub]
  omega

lemma Leading.sumPieces (hl : Leading p N I f i d) (ha : a ≤ d 0)
    (hs : ∀ u ∈ endFace p N I f i d, deltaFace d u ≤ a) :
    endPoly p N I f i d = X^i * (1+X^p)^(d 0-a) *
      ∑ u ∈ endFace p N I f i d, facePiece p a (deltaFace d u) ((f u.1).coeff u.2) := by
  rw [endPoly,Finset.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_assoc,← facePiece_rescale _ (hs u hu) ha]
  obtain ⟨he,hz⟩ := hl.face_index hu
  rw [hz,facePiece,← mul_assoc (X^i),← pow_add,← he]

end ABCHeight.WittArc
