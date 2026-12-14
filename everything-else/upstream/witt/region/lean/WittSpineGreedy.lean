import WittSpineSharp
import WittSpineClip

/-! # The largest base-p subindex below a cutoff, one digit at a time -/

namespace ABCHeight.WittArc.Spine

variable {p b d N U V : ℕ} [Fact p.Prime]

def greedy (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, N, U =>
    if N/p^d%p < U/p^d then N%p^(d+1)
    else p^d*(U/p^d) + greedy p d N (U%p^d)

lemma div_prime (hV : V < p^(d+1)) : V/p^d < p := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
  rwa [← pow_succ']

lemma high_digit (hV : V < p^(d+1)) :
    (¬ p ∣ N.choose V) ↔ (¬ p ∣ N.choose (V%p^d)) ∧ V/p^d ≤ N/p^d%p := by
  have hp := (Fact.out : p.Prime)
  rw [digits d,← small_digits (n := N) (d := d) (Nat.mod_lt V (pow_pos hp.pos _)),
    small_digits (d := 1) (show V/p^d < p^1 by rw [pow_one]; exact div_prime hV),
    pow_one,binomial_below_prime (Nat.mod_lt _ hp.pos)]

lemma greedy_max (N : ℕ) (hU : U < p^d) :
    greedy p d N U ≤ U ∧ (¬ p ∣ N.choose (greedy p d N U)) ∧
    ∀ j ≤ U, ¬ p ∣ N.choose j → j ≤ greedy p d N U := by
  have hp := (Fact.out : p.Prime)
  induction d generalizing U with
  | zero =>
    rw [pow_zero] at hU
    rw [greedy,Nat.choose_zero_right]
    exact ⟨by omega,hp.not_dvd_one,fun j hj _ => by omega⟩
  | succ d ih =>
    have hQ := pow_pos hp.pos d
    have hu := Nat.mod_add_div U (p^d)
    rw [greedy]
    split
    · next h =>
      have hN := Nat.mod_lt N hQ
      have hnn : 0 ≤ U%p^d := Nat.zero_le _
      have hd := Nat.mul_le_mul_left (p^d) h
      rw [Nat.mul_succ] at hd
      refine ⟨by rw [mod_digit]; omega,?_,?_⟩
      · exact (reach_binomial_halfway (T := N) (p := p) (d+1) (P := fun _ => True)
          trivial (fun _ _ _ _ _ _ => trivial)).1
      · intro j hj hw
        exact binom_le ((small_digits (hj.trans_lt hU)).mp hw)
    · next h =>
      obtain ⟨hv,hn,hw⟩ := ih (Nat.mod_lt U hQ)
      have hr := Nat.mod_lt U hQ
      have hG := hv.trans_lt hr
      have hm : p^d*(U/p^d)+greedy p d N (U%p^d) ≤ U := by omega
      refine ⟨hm,?_,?_⟩
      · rw [high_digit (hm.trans_lt hU), add_comm (_ * _),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hG,
          Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt hG, zero_add]
        exact ⟨hn,not_lt.mp h⟩
      · intro j hj hb
        have hju : j/p^d ≤ U/p^d := Nat.div_le_div_right hj
        have hj' := Nat.mod_add_div j (p^d)
        rcases hju.eq_or_lt with he|hl
        · rw [he] at hj'
          have hl := hw (j%p^d) (by omega) ((high_digit (hj.trans_lt hU)).mp hb).1
          omega
        · have hh := Nat.mul_le_mul_left (p^d) hl
          rw [Nat.mul_succ] at hh
          have hr' := Nat.mod_lt j hQ
          omega

end ABCHeight.WittArc.Spine
