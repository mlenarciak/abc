import Mathlib

namespace Triangle
open UniqueFactorizationMonoid

def S (u v : ℕ) := (2*u+v)*v
def T (u v : ℕ) := (u-v)*(u+v)
def Q (a b : ℕ) := a^2+a*b+b^2

theorem identities (u v : ℕ) (h : v ≤ u) :
    Q (S u v) (T u v) = (Q u v)^2 ∧
    S u v * T u v * (S u v + T u v) =
    (u*v*(u+v))*((2*u+v)*(u-v)*(u+2*v)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [S,T,Q,Nat.add_sub_cancel_left]
  constructor <;> ring

theorem forward_identity (u v : ℤ) :
    4*(u^2+u*v+v^2)^3 =
    ((u-v)*(2*u+v)*(u+2*v))^2+27*(u*v*(u+v))^2 := by ring

theorem gcd_dvd_three (u v : ℕ) (h : v ≤ u) (hc : u.Coprime v) :
    (S u v).gcd (T u v) ∣ 3 := by
  let g := (S u v).gcd (T u v)
  have hgS : g ∣ S u v := Nat.gcd_dvd_left ..
  have hgT : g ∣ T u v := Nat.gcd_dvd_right ..
  have hcT : v.Coprime (T u v) := by
    unfold T
    exact ((Nat.coprime_sub_self_left h).mpr hc).symm.mul_right
      ((Nat.coprime_add_self_left).mpr hc).symm
  have hvg : v.Coprime g := hcT.coprime_dvd_right hgT
  have he : g ∣ 2*u+v := hvg.symm.dvd_of_dvd_mul_right hgS
  have hv : g ∣ 3*v^2 := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have e := (ZMod.natCast_eq_zero_iff ..).mpr he
    have t := (ZMod.natCast_eq_zero_iff ..).mpr hgT
    simp only [S,T,Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_ofNat,Nat.cast_pow] at *
    linear_combination (2*(u:ZMod g)-(v:ZMod g))*e-4*t
  exact (hvg.pow_left 2).symm.dvd_of_dvd_mul_right hv

theorem radical_transfer {u v : ℕ} (h : v < u) (hv : 0 < v) :
    radical (S u v * T u v * (S u v + T u v)) ≤
    radical (u*v*(u+v))*(4*(u+v)^3) := by
  rw [(identities u v h.le).2]
  let K := (2*u+v)*(u-v)*(u+2*v)
  have hp : 0<K := by dsimp [K];have := Nat.sub_pos_of_lt h; positivity
  have hk : K ≤ 4*(u+v)^3 := by
    calc
      K ≤ (2*(u+v))*(u+v)*(2*(u+v)) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = _ := by ring
  calc
    _ ≤ radical (u*v*(u+v))*radical K := Nat.le_of_dvd (by positivity) radical_mul_dvd
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr hp.ne').trans hk)

theorem normalized {u v : ℕ} (h : v<u) (hv : 0<v) (hc : u.Coprime v) :
    ∃ a b z : ℕ, 0<a ∧ 0<b ∧ a.Coprime b ∧ Q a b=z^2 ∧
      (u+v)^2 ≤ 6*(a+b) ∧ radical (a*b*(a+b)) ≤ radical (u*v*(u+v))*(4*(u+v)^3) := by
  let g := (S u v).gcd (T u v)
  have hs : 0<S u v := by unfold S; positivity
  have ht : 0<T u v := by unfold T;have := Nat.sub_pos_of_lt h;positivity
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hs
  have hg3 : g≤3 := Nat.le_of_dvd (by decide) (gcd_dvd_three u v h.le hc)
  let a := S u v/g
  let b := T u v/g
  have ha : a*g=S u v := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hb : b*g=T u v := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hq : Q a b*g^2=(Q u v)^2 := by
    rw [← (identities u v h.le).1, ←ha, ←hb]
    unfold Q
    ring
  have hz : g ∣ Q u v := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (by rw [← hq];exact dvd_mul_left ..)
  obtain ⟨z,hz⟩ := hz
  have hr : a*b*(a+b) ∣ S u v*T u v*(S u v+T u v) := by
    refine ⟨g^3,?_⟩
    rw [←ha,←hb]
    ring
  refine ⟨a,b,z, ?_, ?_, Nat.coprime_div_gcd_div_gcd hg, ?_, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, Nat.zero_mul] at ha
    omega
  · apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, Nat.zero_mul] at hb
    omega
  · rw [hz,mul_pow,mul_comm (g^2)] at hq
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<g^2) hq
  · have hh : (u+v)^2 ≤ 2*(S u v+T u v) := by
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h.le
      simp only [S,T,Nat.add_sub_cancel_left]
      nlinarith
    rw [←ha,←hb,←Nat.add_mul] at hh
    nlinarith [Nat.mul_le_mul_left (a+b) hg3]
  · exact (Nat.le_of_dvd (by positivity) (radical_dvd_radical hr (by positivity))).trans (radical_transfer h hv)

end Triangle
#print axioms Triangle.identities
#print axioms Triangle.forward_identity
#print axioms Triangle.gcd_dvd_three
#print axioms Triangle.radical_transfer

#print axioms Triangle.normalized
