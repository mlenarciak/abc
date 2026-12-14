import WittFourPair
import WittFourUpper

/-!
# The complete sharp interpolation by products

The basic section has parameters (p+u,3p−save(u)), with 0≤u≤p.
Products realize all values on the lower half of the bound.
Inversion supplies the other half.
-/

noncomputable section
namespace ABCHeight.WittArc

variable {p b n m : ℕ}

lemma FourBounds.swap (H : FourBounds p b n m) : FourBounds p b m n := by
  obtain ⟨hn,hm,H⟩ := H
  refine ⟨hm,hn,?_⟩
  rw [add_comm m n]
  by_cases hs : 4*(p*b)+(p-1)/2 ≤ n+m
  · exact (Nat.add_le_add_left (min_le_left _ _) _).trans hs
  have hn' := Nat.mod_add_div n p
  have hx : m%p+n%p ≤ n+m-4*(p*b) := by
    have he : m+n%p = n+m-4*(p*b)+p*(4*b-n/p) := by
      have ht : p*(n/p) ≤ p*(4*b) := by
        by_contra! hgt
        have hm₀ := Nat.mul_div_le n p
        have hle : 4*b < n/p := lt_of_not_ge (fun he => hgt.not_ge (Nat.mul_le_mul_left p he))
        have hu := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hle)
        rw [Nat.mul_succ,mul_left_comm p 4] at hu
        omega
      rw [Nat.mul_sub,mul_left_comm p 4]
      rw [mul_left_comm p 4] at ht
      omega
    have hy : m = (n+m-4*(p*b)-n%p)+p*(4*b-n/p) := by omega
    conv_lhs => lhs; rw [hy,Nat.add_mul_mod_self_left]
    have := Nat.mod_le (n+m-4*(p*b)-n%p) p
    omega
  omega

variable {k : Type*} [Field k] [CharP k p] [Infinite k] [Fact p.Prime]

lemma axis_end (p : ℕ) [Fact p.Prime] [CharP k p] : AxisPair k p 1 p (3*p) := by
  have hp := (Fact.out : p.Prime).pos
  simpa only [fourSave,show ¬ 0=p from hp.ne,ite_false,fourCut,Nat.zero_sub,
    Nat.sub_zero,Nat.add_zero] using axisPoly (k := k) (p := p) (Nat.zero_le p)

lemma axis_mid (p : ℕ) [Fact p.Prime] [CharP k p] : AxisPair k p 1 (2*p) (2*p) := by
  simpa only [fourSave,ite_true,show 3*p-p=2*p by omega,two_mul] using
    axisPoly (k := k) (p := p) le_rfl

lemma axis_lower_half (H : FourBounds p b n m) (hs : n ≤ 2*(p*b)) :
    AxisPair k p b n m := by
  obtain ⟨hn,hm,hc⟩ := H
  have hp := (Fact.out : p.Prime).pos
  let t := (n-p*b)/p
  let u := n%p
  have hu : u < p := Nat.mod_lt _ hp
  have he : p*b+u+p*t = n := by
    have he' : (n-p*b)%p = u := by
      rw [← Nat.add_mul_mod_self_left (n-p*b) p b,Nat.sub_add_cancel hn]
    rw [add_assoc,← he',Nat.mod_add_div,Nat.add_sub_of_le hn]
  have ht : t ≤ b := Nat.le_of_mul_le_mul_left (by omega : p*t ≤ p*b) hp
  have J := (axis_mid (k := k) p).pow t
  rw [one_mul,mul_assoc] at J
  rcases Nat.eq_or_lt_of_le ht with hb|hb
  · rw [hb] at J he
    exact J.mono (by omega) (by omega)
  let a := b-t-1
  have ha : a+t+1=b := by unfold a; omega
  have hv := (axis_end (k := k) p).pow a
  rw [one_mul,mul_assoc] at hv
  have K := (hv.mul J).mul (axisPoly (k := k) hu.le)
  rw [ha,fourSave,ite_eq_right hu.ne,fourCut] at K
  have hr : p*a+p*t+p=p*b := by rw [← mul_add,← Nat.mul_succ,Nat.succ_eq_add_one,ha]
  unfold u at *
  exact K.mono (by omega) (by omega)

lemma axis_of_bounds (H : FourBounds p b n m) : AxisPair k p b n m := by
  by_cases hn : n ≤ 2*(p*b)
  · exact axis_lower_half H hn
  by_cases hm : m ≤ 2*(p*b)
  · exact (axis_lower_half H.swap hm).swap
  have J := (axis_mid (k := k) p).pow b
  rw [one_mul,mul_assoc] at J
  exact J.mono (by omega) (by omega)

end ABCHeight.WittArc
