import TriangleLower
import TriangleExceptions

/-! The pairs (1, floor(2^j/3)) give an increasing sequence of heights.
The proof below supplies an explicit lower bound for the count. -/

namespace TriangleCount

open SharpTriangle
open Triangle (Q)
open UniqueFactorizationMonoid
open scoped Classical

def shell (i : ℕ) := 2^(i+2)/3

theorem shell_pos (i : ℕ) : 0 < shell i := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i+2 by omega)
  unfold shell
  omega

theorem shell_miss (i : ℕ) : Miss 1 (shell i) := by
  have hp : ¬3 ∣ 2^(i+2) :=
    fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  apply of_candidates (by decide) (shell_pos i) (Nat.coprime_one_left _)
  exact Or.inr ⟨rfl,i+2,by unfold shell; omega⟩

theorem shell_height (i : ℕ) :
    W 1 (shell i) = (1+shell i)*(1+3*shell i) ∧ W 1 (shell i) ≤ 4^(i+2) := by
  have he := height 1 (shell i)
  rw [divisor (Nat.coprime_one_left _),if_neg (by decide : ¬3 ∣ 1),mul_one] at he
  refine ⟨he,?_⟩
  have hp : ¬3 ∣ 2^(i+2) :=
    fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  rw [he,show 4^(i+2) = 2^(i+2)*2^(i+2) by rw [← sq,← pow_mul,mul_comm (i+2),pow_mul]; rfl]
  have h4 : 4 ≤ 2^(i+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i+2 by omega)
  unfold shell
  exact Nat.mul_le_mul (by omega) (by omega)

theorem shell_growth : StrictMono (fun i => W 1 (shell i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hs : shell i < shell (i+1) := by
    have hh := shell_pos i
    unfold shell at hh ⊢
    rw [show i+1+2=i+2+1 by omega,pow_succ (2:ℕ) (i+2)]
    omega
  rw [(shell_height i).1,(shell_height (i+1)).1]
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)

def shell_pair (i : ℕ) :=
  (min (x 1 (shell i)) (y 1 (shell i)),max (x 1 (shell i)) (y 1 (shell i)))

theorem shell_count (j : ℕ) : j ≤ (exceptions 2 (4^(j+1))).card := by
  have eq (i : ℕ) : (shell_pair i).1 + (shell_pair i).2 = W 1 (shell i) := by
    unfold shell_pair W
    exact min_add_max ..
  have hi : Function.Injective shell_pair := by
    intro k l e
    apply shell_growth.injective
    change W 1 (shell k) = W 1 (shell l)
    rw [← eq,← eq,e]
  conv_lhs => rw [← Finset.card_range j,← Finset.card_image_of_injective _ hi]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hp
  have hl := Finset.mem_range.mp hi'
  let n := shell i
  have hh : W 1 n ≤ 4^(j+1) :=
    (shell_height i).2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hx,hy,hc,⟨k,hk⟩,_⟩ := ordered (by decide : 0 < 1) (shell_pos i) (Nat.coprime_one_left _)
  have he : Small 2 (x 1 n) (y 1 n) := by
    unfold Small
    rw [Real.rpow_two]
    exact_mod_cast shell_miss i
  change (min (x 1 n) (y 1 n),max (x 1 n) (y 1 n)) ∈ _
  dsimp only [n] at hh he ⊢
  unfold W at hh
  simp only [exceptions,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  rcases le_total (x 1 (shell i)) (y 1 (shell i)) with e|e
  · rw [min_eq_left e,max_eq_right e]
    exact ⟨⟨by omega,by omega⟩,hx,e,hc,hh,he,k,hk⟩
  · rw [min_eq_right e,max_eq_left e]
    refine ⟨⟨by omega,by omega⟩,hy,e,hc.symm,by omega,?_,k,?_⟩
    · unfold Small at he ⊢
      rwa [add_comm,mul_comm (y ..)]
    · rw [← hk,Q,Q]; ring

end TriangleCount

#print axioms TriangleCount.shell_miss
#print axioms TriangleCount.shell_growth
#print axioms TriangleCount.shell_count
