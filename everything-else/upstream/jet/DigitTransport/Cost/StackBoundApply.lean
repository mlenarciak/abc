module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Cost.StackBoundInterface
import OAI.NumberTheory.ABC.Cost.StackBoundProof
import DigitTransport.Cost.DataBasic
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

noncomputable section

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.DigitTransport.Cost.StackBound
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.StackBound

private lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

private lemma loss {S W : ℝ} (hW : 1 ≤ W) (wS : W ≤ S) (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scale.priceScene S W hS1 hW)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S))
    (hd : Real.log (Nat.card δ) ≤ n * (13000000 * S ^ 7 * W * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * (S ^ 10 * W * packetScale S) := by
  have ht : s.t = 1 / (4000000000000 * S ^ 14 * W^2) := hs ▸ rfl
  have hg : s.g = 13000000 * S ^ 7 * W := hs ▸ rfl
  have hpacket := packetScale_pos S
  have hscale : s.t ^ 2 * (n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)) = n * (S ^ 10 * W * packetScale S) := by rw [ht]; have : 0 < S := zero_lt_one.trans_le hS1; field_simp; ring
  have hpos : 0 ≤ n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S) := by positivity
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * (S ^ 10 * W * packetScale S) / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * (S ^ 10 * W * packetScale S) / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * (S ^ 10 * W * packetScale S) / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (13000000 * S ^ 7 * W * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S))) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * (16000000000000000000000000 * S ^ 38 * W^5 * packetScale S)) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * (S ^ 10 * W * packetScale S) / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ (S ^ 10 * W * packetScale S) / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ 13000000 * S ^ 7 * W + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ 13000000 * S ^ 8 + 1 := by rw [pow_succ S 7, ← mul_assoc]; gcongr
      _ ≤ S ^ 9 := by
        linarith only [one_le_pow₀ (n := 8) hS1,
          mul_le_mul_of_nonneg_right (show 10^10 ≤ S by exact hS)
            (show 0 ≤ S ^ 8 by positivity)]
      _ ≤ S ^ 10 / 2 := by
        linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ S by linarith only [hS])
          (show 0 ≤ S ^ 9 by positivity)]
      _ ≤ (S ^ 10 * W * packetScale S) / 2 := by
        exact div_le_div_of_nonneg_right
          ((le_mul_of_one_le_right (by positivity) hW).trans
          (le_mul_of_one_le_right (by positivity) (packetScale_one _))) (by norm_num)
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

private lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (Int.castRingHom K)

private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((Int.castRingHom K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr <| d.det_ne i j

omit [NumberField K] in
private lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp

private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

private lemma bench_eq (d : Data K σ) :
    benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [benchmark, fee, Data.P, Nat.card_eq_fintype_card]

private lemma fee_loss (d : Data K σ) :
    let g A L M T := fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * (σ.S ^ 10 * σ.W * packetScale σ.S) := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  apply loss σ.one_le_W σ.W_hi σ.hS hS1 σ.scene rfl
  · positivity
  · exact log_card d.size_minus
  · exact log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  rw [bench_eq d] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d) _) lo, up⟩

end OAI.NumberTheory.ABC.DigitTransport.Cost.StackBound

namespace OAI.NumberTheory.ABC.DigitTransport.Cost
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.StackBound

/-- Uniform bounds for stacks, as specialized to the master scale choices.
Nontrivial U has a full block from label 0; C has one by definition. -/
public theorem boundSpec : BoundSpec := by
  intro K _ _ σ d H dec
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply StackBound.inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply StackBound.inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i

end OAI.NumberTheory.ABC.DigitTransport.Cost
