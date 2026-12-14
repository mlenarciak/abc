import WittPentDigits

/-! # Reflecting an interpolation point into the opposite interval -/

namespace ABCHeight.WittArc.Pent

variable {p u v : ℕ}

lemma price_translate (p a n : ℕ) (hp : 0 < p) :
    fivePrice p (n+p^2*a) = fivePrice p n := by
  unfold fivePrice
  dsimp only
  rw [sq,mul_assoc,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left]

lemma price_digits (hu : u < p) (hv : v < p) :
    fivePrice p (p*u+v) =
      if u < cDigit p then p*u+v else p*cDigit p+min v (dDigit p) := by
  have hp := Nat.zero_lt_of_lt hu
  unfold fivePrice
  dsimp only
  rw [add_comm (p*u),Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hv,zero_add,
    Nat.mod_eq_of_lt hu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,add_comm v (p*u)]
  rfl

lemma mirror (hc : cDigit p ≤ u) (hu : u < p) (hv : v < p) (hs : 0 < gain p u v) :
    ∃ a b, cDigit p ≤ a ∧ a < p ∧ b < p ∧ (2*p < 3*u → 3*a ≤ 2*p) ∧
      p*a+b+gain p u v = p^2 ∧ p^2 ≤ p*u+v+gain p a b := by
  have hp := Nat.zero_lt_of_lt hv
  have hh := cDigit_lt hp
  have hpu := congrArg (p * ·) (Nat.sub_add_cancel hc)
  rw [mul_add] at hpu
  by_cases hw : fine p v = 0
  · have hi : cDigit p < u := by
      by_contra! h
      rw [gain,hw,cut,Nat.sub_eq_zero_of_le h,mul_zero] at hs
      omega
    let a := p-u+cDigit p
    have ha : cDigit p ≤ a := by unfold a; omega
    refine ⟨a,0,ha,by unfold a; omega,hp,by unfold a; omega,?_,?_⟩
    · have he := congrArg (p * ·) (show a+(u-cDigit p)=p by unfold a; omega)
      rw [mul_add,← sq] at he
      rw [gain,hw,cut]
      omega
    · have he := congrArg (p * ·) (show u+(a-cDigit p)=p by unfold a; omega)
      rw [mul_add,← sq] at he
      rw [gain,cut]
      omega
  · let a := p-u+cDigit p-1
    let b := p-fine p v
    have ha : cDigit p ≤ a := by unfold a; omega
    have hb : b < p := by unfold b; omega
    have hw' := fine_le p v
    have hcut : fine p b = p-v := by unfold b fine; unfold fine at hw; omega
    refine ⟨a,b,ha,by unfold a; omega,hb,by unfold a; omega,?_,?_⟩
    · have he := congrArg (p * ·) (show a+(u-cDigit p)+1=p by unfold a; omega)
      rw [mul_add,mul_add,mul_one,← sq] at he
      rw [gain,cut]
      unfold b
      omega
    · have he := congrArg (p * ·) (show u+(a-cDigit p)+1=p by unfold a; omega)
      rw [mul_add,mul_add,mul_one,← sq] at he
      rw [gain,cut,hcut]
      omega

end ABCHeight.WittArc.Pent
