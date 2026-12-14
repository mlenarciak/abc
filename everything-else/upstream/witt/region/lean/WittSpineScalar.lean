import WittSpineProduct
import WittSpinePays

/-! # Constructing the scalar separation at a Lucas-digit threshold -/

noncomputable section
namespace ABCHeight.WittArc.Spine

variable {k : Type*} [Field k] {p d t q v : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma coarse (ht : t ≤ d+1) (G : Pays p d t q v)
    (hsmall : lowerCapacity p (d+1) (q%p^d) < t*p^d) :
    Span k p (d+1) (t*p^d) q v 0 0 := by
  by_cases hu : t*p^d ≤ q
  · exact Span.left (by omega) (by omega)
  have hp := (Fact.out : p.Prime)
  have hq : q/p^d < t := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by omega)
  have hw := (reach_binomial_halfway (p := p) (T := q) d (P := fun _ => True)
    trivial (fun _ _ _ _ _ _ => trivial)).1
  have hc := G _ hw hsmall
  have hr := Nat.mod_add_div q (p^d)
  rw [mul_comm (p^d)] at hr
  have hh := basic (k := k) (p := p) (d := d) (i := q/p^d) (j := t-q/p^d) (by omega)
  rw [Nat.add_sub_of_le hq.le] at hh
  exact hh.shift le_rfl (by rw [zero_add]; exact Nat.div_mul_le_self _ _) (by rw [Nat.sub_mul]; omega)

theorem span_of_pays (hl : 0 < t) (ht : t ≤ d+1) (G : Pays p d t q v) :
    Span k p (d+1) (t*p^d) q v 0 0 := by
  induction d generalizing t q v with
  | zero =>
    apply coarse ht G
    simpa [lowerCapacity,Nat.mod_one] using hl
  | succ d ih =>
    by_cases h : lowerCapacity p (d+2) (q%p^(d+1)) < t*p^(d+1)
    · exact coarse ht G h
    obtain ⟨c,L,hL,hL',hc,ht'⟩ := split_large hl (not_lt.mp h)
    have hsum : t*p^(d+1) = (d+1)*p^d*c+L*p^d := by
      rw [pow_succ',← mul_assoc,ht']
      ring
    rw [hsum]
    refine multi (d := d) (by omega) le_rfl (by omega) ?_
    intro i _ hi
    change Span k p (d+2) (L*p^d) q v (0+i*p^d) (0+((d+2)*c-i)*p^d)
    have hu := G.cover hc ht' hL
    have he : i*p^d + ((d+2)*c-i)*p^d + L*p^d ≤ q+v := by
      rw [← add_mul, Nat.add_sub_of_le (hi.trans (Nat.mul_le_mul_right _ (by omega)))]
      exact hu
    by_cases hs : i*p^d ≤ q
    · by_cases hv : ((d+2)*c-i)*p^d ≤ v
      · have hb := ih hL hL' (G.descend hc ht' hL' i hi hs)
        exact hb.shift (by omega) (by omega) (by omega)
      · exact Span.left (by omega) (by omega)
    · exact Span.right (by omega) (by omega)

end ABCHeight.WittArc.Spine
