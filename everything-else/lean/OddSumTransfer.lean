import Iut.Abc.Classical
import Mathlib

namespace ABCFanout.OddSumTransfer
open UniqueFactorizationMonoid

def target (a b m : ℕ) := a^m+b^m
noncomputable def sourceRad (a b : ℕ) := radical (a*b*(a+b))
noncomputable def targetRad (a b m : ℕ) := radical (a^m*b^m*target a b m)
def quotient (a b m : ℕ) := target a b m/(a+b)

theorem arithmetic {a b m : ℕ} (hm : Odd m) (ha : 0<a) (hb : 0<b) (cp : a.Coprime b) :
    (a^m).Coprime (b^m) ∧ (a+b)*quotient a b m=target a b m ∧
    targetRad a b m ∣ sourceRad a b*quotient a b m ∧
    (a+b)*targetRad a b m≤target a b m*sourceRad a b ∧
    target a b m≤(a+b)^m ∧ quotient a b m≤(a+b)^(m-1) := by
  let c := a+b
  let q := quotient a b m
  have hp := (cp.pow_left m).pow_right m
  have co : (a^m*b^m).Coprime (target a b m) := (by
    unfold target
    exact (by simpa using hp : (a^m).Coprime (a^m+b^m)).mul_left
      (by simpa using hp.symm : (b^m).Coprime (a^m+b^m)))
  have orig : (a*b).Coprime c := (by simpa [c] using cp : a.Coprime c).mul_left
    (by simpa [c] using cp.symm : b.Coprime c)
  have cq : c*q=target a b m := Nat.mul_div_cancel' (hm.nat_add_dvd_pow_add_pow a b)
  have tr : targetRad a b m=radical (a*b)*radical (c*q) := by
    unfold targetRad
    rw [radical_mul (Nat.coprime_iff_isRelPrime.mp co),←mul_pow,radical_pow _ hm.pos.ne',cq]
  have sr : sourceRad a b=radical (a*b)*radical c :=
    radical_mul (Nat.coprime_iff_isRelPrime.mp orig)
  have dv : targetRad a b m ∣ sourceRad a b*q := by
    rw [tr,sr,mul_assoc]
    exact mul_dvd_mul_left _ (radical_mul_dvd.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self))
  have pos : 0<target a b m := by unfold target; positivity
  have qp : 0<q := by
    by_contra! h
    replace h : q=0 := by omega
    rw [h,mul_zero] at cq
    omega
  have price := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) qp) dv
  have upper := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le b) hm.pos.ne'
  refine ⟨hp,cq,dv,?_,upper,?_⟩
  · calc
      _ ≤ c*(sourceRad a b*q) := Nat.mul_le_mul_left _ price
      _ = (c*q)*sourceRad a b := by ring
      _ = _ := by rw [cq]
  · have eq : c^m=c*c^(m-1) := by
      nth_rw 1 [show m=(m-1)+1 by have := hm.pos; omega]
      rw [pow_succ,mul_comm]
    exact Nat.le_of_mul_le_mul_left (by rw [←eq,cq]; exact upper) (by dsimp [c]; omega)

def PositiveSumABC (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ a b : ℕ, 0<a → 0<b → a.Coprime b →
    (target a b m:ℝ)≤K*(targetRad a b m:ℝ)^(1+ε)

theorem classicalABC_iff_positiveSum {m : ℕ} (hm : Odd m) :
    Iut.ClassicalABC ↔ PositiveSumABC m := by
  constructor
  · intro h ε he
    obtain ⟨K,hK⟩ := h ε he
    exact ⟨K,fun a b ha hb cp => hK _ _ _ (pow_pos ha m) (pow_pos hb m)
      ((cp.pow_left m).pow_right m) rfl⟩
  · intro h ε he
    let M : ℝ := m
    let δ := ε/(M+(M-1)*ε)
    let T := (M+(M-1)*ε)/M
    have mp : 1≤M := by dsimp [M]; exact_mod_cast (show 1 ≤ m from hm.pos)
    have mpos : 0<M := by linarith
    have dp : 0<M+(M-1)*ε := by nlinarith
    have dpos : 0<δ := div_pos he dp
    have tp : 0<T := div_pos dp mpos
    have e₁ : T*(1+δ)=1+ε := by dsimp [T,δ]; field_simp; ring
    have e₂ : T*(1-δ*(M-1))=1 := by dsimp [T,δ]; field_simp; ring
    obtain ⟨K,hK⟩ := h δ dpos
    let L := max 1 K
    have lp : 0<L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨Real.exp (T*Real.log L),?_⟩
    intro a b c ha hb cp sum
    subst c
    let c : ℝ := (a+b:ℕ)
    let R : ℝ := sourceRad a b
    let q : ℝ := quotient a b m
    let H : ℝ := target a b m
    let S : ℝ := targetRad a b m
    obtain ⟨_,cq,dv,_,_,qu⟩ := arithmetic hm ha hb cp
    have cpos : 0<c := by dsimp [c]; positivity
    have hpos : 0<H := by dsimp [H,target]; positivity
    have rp : 0<R := by dsimp [R,sourceRad]; exact_mod_cast Nat.radical_pos _
    have sp : 0<S := by dsimp [S,targetRad]; exact_mod_cast Nat.radical_pos _
    have eq : c*q=H := by dsimp [c,q,H]; exact_mod_cast cq
    have qp : 0<q := pos_of_mul_pos_right (eq.symm ▸ hpos) cpos.le
    have qnat : 0<quotient a b m := by change 0<((quotient a b m : ℕ):ℝ) at qp; exact_mod_cast qp
    have price : S≤R*q := by dsimp [S,R,q]; exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) qnat) dv
    have qu' : q≤c^(m-1) := by dsimp [c,q]; exact_mod_cast qu
    have logq := Real.log_le_log qp qu'
    rw [Real.log_pow,Nat.cast_sub (show 1 ≤ m from hm.pos),Nat.cast_one] at logq
    change _≤(M-1)*Real.log c at logq
    have logS := Real.log_le_log sp price
    rw [Real.log_mul rp.ne' qp.ne'] at logS
    have bound : H≤L*S^(1+δ) := (hK a b ha hb cp).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg sp.le _))
    have lhs := Real.log_le_log hpos bound
    rw [←eq,Real.log_mul cpos.ne' qp.ne',Real.log_mul lp.ne' (Real.rpow_pos_of_pos sp _).ne',
      Real.log_rpow sp] at lhs
    have v := mul_le_mul_of_nonneg_left logS (show 0≤1+δ by linarith)
    have v' := mul_le_mul_of_nonneg_left logq dpos.le
    have trimmed : (1-δ*(M-1))*Real.log c≤Real.log L+(1+δ)*Real.log R := by linarith
    have mult := mul_le_mul_of_nonneg_left trimmed tp.le
    rw [←mul_assoc,e₂,one_mul,mul_add,←mul_assoc,e₁] at mult
    change c≤Real.exp (T*Real.log L)*R^(1+ε)
    rw [←Real.log_le_log_iff cpos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos rp _)),
      Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_exp,Real.log_rpow rp]
    exact mult

#print axioms arithmetic
#print axioms classicalABC_iff_positiveSum
end ABCFanout.OddSumTransfer
