import SmallResidues
import CyclotomicParts

/-!
# Quantitative growth of all three squarefree parts

The grid estimate applies to each reduced factor. If 2 L divides
r²-s², it also applies separately to every new factor obtained by
tripling the exponent. The squarefree parts multiply without overlap.
-/

namespace TriangleArticle.Prescribed

open FourMarks
open FreshFactor (sf)
open TriangleKernel (F)
open SmallResidues (squarefree_lower)
variable {B x y z r s k i j p a b m : ℕ}

def Local (B a : ℕ) : Prop :=
  a%8 = 1 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B →
    ¬p ∣ a ∧ IsSquare (a:ZMod p)

theorem Local.bound (ha : Local B a) (hn : ¬IsSquare a) :
    (B+1)^2 < sf a := squarefree_lower ha.1 hn ha.2

private theorem factor_test (f : Family x y z) (hd : period B ∣ y) (h₈ : m%8=1)
    (e : 2*m=2*x^2+a*y^2) : Local B m := by
  refine ⟨h₈,fun p hp h₂ ht => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hy : p ∣ y := (dvd_period hp.pos ht).trans hd
  have hY : (y:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hy
  have hX : (x:ZMod p) ≠ 0 := fun he =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((ZMod.natCast_eq_zero_iff ..).mp he)
      hy (xy_coprime f)
  have he := congrArg (fun t : ℕ => (t:ZMod p)) e
  push_cast at he
  rw [hY,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  have h₂' : (2:ZMod p) ≠ 0 := by
    intro ht
    have hv : p ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by norm_num; exact ht)
    exact h₂ (((Nat.dvd_prime Nat.prime_two).mp hv).resolve_left hp.ne_one)
  have ht := mul_left_cancel₀ h₂' he
  rw [← ZMod.natCast_eq_zero_iff,ht]
  exact ⟨pow_ne_zero _ hX,IsSquare.sq _⟩

/-- The diagonal multiplier has no prime at most B and is a square
modulo every odd prime up to B. This is inherited by a quotient. -/
theorem Local.quotient (ha : Local B a) (hab : Local B (a*b)) : Local B b := by
  have h := hab.1
  rw [Nat.mul_mod,ha.1,one_mul,Nat.mod_mod] at h
  refine ⟨h,fun p hp h₂ ht => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd,hs⟩ := ha.2 p hp h₂ ht
  obtain ⟨hd',hs'⟩ := hab.2 p hp h₂ ht
  have hn : (a:ZMod p) ≠ 0 := fun he => hd ((ZMod.natCast_eq_zero_iff ..).mp he)
  rw [Nat.cast_mul] at hs'
  exact ⟨fun he => hd' (dvd_mul_of_dvd_right he _),
    by simpa only [mul_div_cancel_left₀ _ hn] using hs'.div hs⟩

/-- No condition on the power exponent is needed for these three lower bounds. -/
theorem three_lower (f : Family x y z) (hy : 2 ∣ y) (hd : period B ∣ y) :
    (B+1)^2 < sf (x^2+y^2) ∧ (B+1)^2 < sf ((2*x^2+y^2)/2) ∧
    (B+1)^2 < sf (x^2+2*y^2) := by
  have hr := residues f
  have he : 2*x^2+y^2=2*((2*x^2+y^2)/2) := by omega
  obtain ⟨h₁,h₃,h₂⟩ := nonsquares f
  refine ⟨?_,?_,?_⟩
  · exact (factor_test (a:=2) f hd (by omega) (by ring)).bound h₁
  · exact (factor_test (a:=1) f hd (by omega) (by rw [← he,one_mul])).bound (h₂ _ he)
  · exact (factor_test (a:=4) f hd (by omega) (by ring)).bound h₃

private theorem sf_mul (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    sf (a*b) = sf a * sf b := by
  obtain ⟨u,eu,su⟩ := TriangleKernel.representation a
  obtain ⟨v,ev,sv⟩ := TriangleKernel.representation b
  have h := (Nat.squarefree_mul (Nat.Coprime.of_dvd (sf_dvd _) (sf_dvd _) hc)).mpr ⟨su,sv⟩
  apply FreshFactor.kernel_of_repr (z:=u*v) (by positivity) h
  calc
    _ = (u^2*sf a)*(v^2*sf b) := by ring
    _ = _ := by rw [eu,ev]

theorem Aligned.local_main (ht : Aligned B r s) (h : Pair r s) (hk : 0 < k) :
    Local B (mainPart r s k) := by
  obtain ⟨x,y,z,g⟩ := h.image hk
  have hr := (h.main hk).2.1
  rw [← g.main.1] at hr ⊢
  exact factor_test (a:=2) g.fam (ht.divides h g) (by omega) (by ring)

theorem Aligned.extra_lower (ht : Aligned B r s) (h : Pair r s) (hk : 0 < k) :
    (B+1)^2 < sf (extra r s k) := by
  have hu := ht.local_main h (Nat.mul_pos hk (by decide : 0 < 3))
  rw [extra_product h hk] at hu
  exact ((ht.local_main h hk).quotient hu).bound (h.new_piece hk).2

theorem Aligned.first_lower (ht : Aligned B r s) (h : Pair r s) (hk : 0 < k) (j : ℕ) :
    ((B+1)^2)^(j+1) < sf (mainPart r s (k*3^j)) := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one,pow_one]
    exact (ht.local_main h hk).bound (h.main hk).2.2.1
  | succ j ih =>
    have hu : 0 < k*3^j := by positivity
    rw [pow_succ 3,← mul_assoc,extra_product h hu,
      sf_mul (h.main hu).1 (h.new_piece hu).1 (extra_coprime h hu),pow_succ _ (j+1)]
    exact Nat.mul_lt_mul_of_lt_of_lt ih (ht.extra_lower h hu)

/-- Every added tripling contributes another full quadratic factor. -/
theorem Restricted.growth (ht : Restricted B (k*3^j) x y z) (hk : 0 < k) :
    2*(B+1)^(2*(j+3)) < sf (F (x^2) (y^2)) := by
  obtain ⟨r,s,h,g,aligned⟩ := ht.2
  have hf := g.fam
  have hr := residues hf
  have hy := g.even
  have he : 2*x^2+y^2=2*((2*x^2+y^2)/2) := by omega
  have hu := (combined hf (l:=1) (m:=2) (A:=x^2+y^2) (by rw [one_mul]) he
    rfl (by decide) (by omega) (by omega) (by omega)).2
  have ha := aligned.first_lower h hk j
  rw [← g.main.1] at ha
  obtain ⟨_,hb,hc⟩ := three_lower hf hy ht.1
  rw [hu,pow_mul,pow_succ _ (j+2),pow_succ _ (j+1)]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha hb) hc) (by decide)

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.three_lower
#print axioms TriangleArticle.Prescribed.Aligned.extra_lower
#print axioms TriangleArticle.Prescribed.Aligned.first_lower
#print axioms TriangleArticle.Prescribed.Restricted.growth
