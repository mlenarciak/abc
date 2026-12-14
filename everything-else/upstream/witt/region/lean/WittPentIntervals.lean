import WittPentMirror
import WittPentRowRight

/-! # Three intervals cover the full region when the top exponent is one -/

noncomputable section
namespace ABCHeight.WittArc.Pent

variable {k : Type*} [Field k] {p u v n m : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma first_interval (hc : cDigit p ≤ u) (hu : u < p) (hv : v < p) :
    Pair k p 1 (p^2+p*u+v) (4*p^2-gain p u v) :=
  Twin.pair first_twin (first_left hc hu hv) (first_right hc hu hv) (first_axis hu)

lemma mid_interval (hc : cDigit p ≤ u) (hu : u < p) (hv : v < p)
    (hr : 3*u ≤ 2*p) :
    Pair k p 1 (2*p^2+p*u+v) (3*p^2-gain p u v) :=
  Twin.pair mid_twin (mid_left hc hv hr) (mid_right hc hu hv hr) mid_axis

lemma interval_total {i : ℕ} (hi : i ≤ 2) (hu : u < p) (hv : v < p)
    (hn : n=(1+i)*p^2+p*u+v)
    (hm : 5*p^2+fivePrice p n ≤ n+m) :
    Pair k p 1 n m := by
  have hp := (Fact.out : p.Prime).pos
  have hp' : fivePrice p n =
      if u < cDigit p then p*u+v else p*cDigit p+min v (dDigit p) := by
    rw [hn,show (1+i)*p^2+p*u+v=p*u+v+p^2*(1+i) by ring,price_translate p _ _ hp,
      price_digits hu hv]
  rw [hp'] at hm
  have hb (h : 5*p^2+(p*u+v) ≤ n+m) : Pair k p 1 n m := by
    interval_cases i <;> norm_num at hn
    · exact first_base.mono (by omega) (by omega)
    · exact center_base.mono (by omega) (by omega)
    · exact center_base.swap.mono (by omega) (by omega)
  split at hm
  · exact hb hm
  next h =>
    have hc := le_of_not_gt h
    have hg := gain_parts (v := v) hc
    by_cases hw : 0 < gain p u v
    · obtain ⟨a,b,ha,ha',hb',hr,hs,hs'⟩ := mirror hc hu hv hw
      interval_cases i <;> norm_num at hn
      · exact (first_interval hc hu hv).mono (by omega) (by omega)
      · rcases le_or_gt (3*u) (2*p) with h2|h2
        · exact (mid_interval hc hu hv h2).mono (by omega) (by omega)
        · exact (mid_interval ha ha' hb' (hr h2)).swap.mono (by omega) (by omega)
      · exact (first_interval ha ha' hb').swap.mono (by omega) (by omega)
    · apply hb
      omega

lemma one_pair (hn : p^2 ≤ n) (hm : p^2 ≤ m)
    (ht : 5*p^2 + fivePrice p n ≤ n+m) : Pair k p 1 n m := by
  by_cases h : 4*p^2 ≤ n
  · exact first_base.swap.mono h hm
  have hp := (Fact.out : p.Prime).pos
  have hp' := pow_pos hp 2
  let i := (n-p^2)/p^2
  let a := (n-p^2)%p^2
  have hi : i < 3 := by
    unfold i
    rw [Nat.div_lt_iff_lt_mul hp']
    omega
  have hu : a/p < p := by
    rw [Nat.div_lt_iff_lt_mul hp,← sq]
    exact Nat.mod_lt _ hp'
  apply interval_total (Nat.le_of_lt_succ hi) hu (Nat.mod_lt a hp) _ ht
  have he : a+p^2*i=n-p^2 := Nat.mod_add_div ..
  have hu' := Nat.mod_add_div a p
  rw [mul_comm (1+i),mul_add,mul_one]
  omega

end ABCHeight.WittArc.Pent
