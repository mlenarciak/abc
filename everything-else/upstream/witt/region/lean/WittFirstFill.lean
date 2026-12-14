import WittFirstBlock

/-!
# Realizing all admissible multiples

Construct from the highest coordinate down. Whenever the target fits
within a whole number of highest blocks, lower slots may be chosen
inside one block to attain exactly the desired multiple.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset

lemma capacity_decomp (p h q : ℕ) :
    lowerCapacity p (h+1) q =
      lowerCapacity p h (q%p^h)+(h+1)*(p^h*(q/p^h)) := by
  let c := p^h*(q/p^h)
  have he (t : ℕ) (ht : t ∈ range h) :
      p^t * (q/p^t) = p^t * ((q%p^h)/p^t) + c := by
    have hu := Nat.mod_add_div q (p^t)
    have hv := Nat.mod_add_div (q%p^h) (p^t)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (mem_range.mp ht).le)] at hv
    have hw := Nat.mod_add_div q (p^h)
    unfold c
    omega
  rw [lowerCapacity,sum_range_succ,sum_congr rfl he,sum_add_distrib,sum_const,
    card_range,smul_eq_mul,Nat.succ_mul,add_assoc]
  rfl

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

lemma fill_capacity {h d q W : ℕ} (hd : d ≤ h) (hq : p^d ∣ q)
    (hw : p^h ∣ W) (hb : W ≤ lowerCapacity p (h+1) q) :
    ∃ (e : Exp) (R : MP k), GapSlots p (h+1) W (p^d) e R ∧
        wt p e ≤ q := by
  have hp := (Fact.out : p.Prime).pos
  induction h, hd using Nat.le_induction generalizing q W with
  | base =>
    rw [capacity_decomp,Nat.mod_eq_zero_of_dvd hq,Nat.mul_div_cancel' hq] at hb
    have hz : lowerCapacity p d 0 = 0 := by simp [lowerCapacity]
    rw [hz,zero_add] at hb
    simpa only [Nat.mul_div_cancel' hq] using
      fill_top (p := p) (k := k) d (q/p^d) W hw (by rwa [Nat.mul_div_cancel' hq])
  | succ h hd ih =>
    let a := q/p^(h+1)
    let r := q%p^(h+1)
    let A := p^(h+1)*a
    let B := (h+1+1)*A
    have he : r+A = q := Nat.mod_add_div ..
    have H := Nat.pow_le_pow_right hp (Nat.le_succ_of_le hd)
    by_cases hle : W ≤ B
    · obtain ⟨e,R,G,hs⟩ := fill_top (p := p) (k := k) (h+1) a W hw hle
      exact ⟨e,R,G.mono le_rfl H,hs.trans (Nat.mul_div_le ..)⟩
    obtain ⟨e,R,G,hs⟩ := fill_top (p := p) (k := k) (h+1) a B
      (dvd_mul_of_dvd_right (dvd_mul_right ..) _) le_rfl
    have hr : p^d ∣ r := (Nat.dvd_mod_iff (pow_dvd_pow p (by omega : d ≤ h+1))).mpr hq
    have hu : p^h ∣ W-B := by
      apply dvd_trans (pow_dvd_pow p (Nat.le_succ h))
      exact Nat.dvd_sub hw (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    rw [capacity_decomp] at hb
    have hv : W-B ≤ lowerCapacity p (h+1) r := Nat.sub_le_iff_le_add.mpr hb
    obtain ⟨f,S,J,ht⟩ := ih hr hu hv
    have hg := (J.mono (Nat.le_succ _) le_rfl).mul (G.mono le_rfl H)
    rw [Nat.sub_add_cancel (by omega : B ≤ W)] at hg
    refine ⟨_,_,hg,?_⟩
    rw [wt_add]
    exact (Nat.add_le_add ht hs).trans he.le

end ABCHeight.WittArc
