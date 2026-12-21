import SumCoordinates

/-!
# Counting by the squarefull parts

Fix the three values m/rad(m). The associated squarefull divisors
of a,b,c divide a determinant of every two points in the same class.
Counting fractions in a scaled rectangle accounts for small summands.
-/

namespace TriangleCount

open UniqueFactorizationMonoid Finset

variable {H K R k L : ℕ} {u v : Pair} {s : Finset Pair}

def Thin (K : ℕ) (u : Pair) : Prop := A u ≤ K*triple excess u

theorem det_dvd (hu : Valid H u) (hv : Valid H v) (he : key excess u=key excess v) :
    triple excess u * triple rho u ∣ A v*C u-A u*C v := by
  simp only [key,Prod.mk.injEq] at he
  have ha := active_dvd hu.pos
  have hb := active_dvd hu.bpos
  have hc := active_dvd hu.cpos
  have da : active (A u) ∣ A v := by
    rw [active,rho,he.1]
    exact active_dvd hv.pos
  have db : active (B u) ∣ B v := by
    rw [active,rho,he.2.1]
    exact active_dvd hv.bpos
  have dc : active (C u) ∣ C v := by
    rw [active,rho,he.2.2]
    exact active_dvd hv.cpos
  have ea := Nat.dvd_sub (dvd_mul_of_dvd_left da (C u)) (dvd_mul_of_dvd_left ha (C v))
  have eb : active (B u) ∣ A v*C u-A u*C v := by
    have hh : A v*C u+B v*C u=A u*C v+B u*C v := by unfold C; ring
    rw [show A v*C u-A u*C v=B u*C v-B v*C u by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left db _)
  have ec := Nat.dvd_sub (dvd_mul_of_dvd_right hc (A v)) (dvd_mul_of_dvd_right dc (A u))
  have hm := Nat.Coprime.of_dvd ha hb hu.cop
  have hp := (Nat.Coprime.of_dvd ha hc hu.left).mul_left (Nat.Coprime.of_dvd hb hc hu.right)
  rw [show triple excess u*triple rho u=active (A u)*active (B u)*active (C u) by
    unfold triple active; ring]
  exact hp.mul_dvd_of_dvd_of_dvd (hm.mul_dvd_of_dvd_of_dvd ea eb) ec

def numerator (H : ℕ) (u : Pair) : ℕ := H*A u
def denominator (H T : ℕ) (u : Pair) : ℕ := H*A u+T*C u

private theorem box (hu : Valid H u) {T : ℕ} (ht : A u ≤ T) :
    0 < denominator H T u ∧ numerator H u ≤ denominator H T u ∧
    denominator H T u ≤ 2*H*T := by
  have hp := hu.pos
  have hH := hu.cpos.trans_le hu.bound
  unfold numerator denominator
  refine ⟨by positivity,by omega,?_⟩
  have h₁ := Nat.mul_le_mul_left H ht
  have h₂ := Nat.mul_le_mul_left T hu.bound
  linarith only [h₁,h₂]

theorem lattice_gap (hu : Valid H u) (hv : Valid H v)
    (hu' : Thin K u) (hv' : Thin K v) (he : key excess u=key excess v)
    (hlt : A u*C v < A v*C u) :
    Gap (numerator H) (denominator H (K*triple excess u)) (triple rho u) (4*K*H) u v := by
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (det_dvd hu hv he)
  have he' : triple excess u = triple excess v := by
    simp only [key,Prod.mk.injEq] at he
    rw [triple,triple,he.1,he.2.1,he.2.2]
  let T := K*triple excess u
  let R := triple rho u
  have hu₀ : A u ≤ T := hu'
  have hv₀ : A v ≤ T := by unfold T; rw [he']; exact hv'
  have hdet : A u*C v + triple excess u*R ≤ A v*C u := by unfold R; omega
  unfold Gap
  calc
    _ ≤ R*(2*H*T)*(2*H*T) + 4*K*H*numerator H u*denominator H T v := by
      exact Nat.add_le_add_right (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (box hu hu₀).2.2) (box hv hv₀).2.2) _
    _ = 4*K*H*(H*A u)*(H*A v)+4*K*H*H*T*(A u*C v+triple excess u*R) := by
      unfold T numerator denominator
      ring
    _ ≤ 4*K*H*(H*A u)*(H*A v)+4*K*H*H*T*(A v*C u) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hdet) _
    _ = _ := by unfold T denominator numerator; ring

theorem lattice_fiber (hK : 0 < K) (hr : 0 < R) (hrH : R ≤ H)
    (hs : ∀ u ∈ s, Valid H u ∧ Thin K u ∧ triple rho u = R)
    {t : ℕ × ℕ × ℕ} (ht : ∀ u ∈ s, key excess u=t) :
    s.card ≤ 2*(4*K)*(H/R) := by
  let T := K*(t.1*t.2.1*t.2.2)
  have he (u) (h : u ∈ s) : K*triple excess u=T := by
    unfold T
    rw [← ht u h]
    rfl
  have split (u) (hu : u ∈ s) (v) (hv : v ∈ s) (hlt : A u*C v < A v*C u) :
      Gap (numerator H) (denominator H T) R (4*K*H) u v := by
    rw [← he u hu,← (hs u hu).2.2]
    exact lattice_gap (hs u hu).1 (hs v hv).1 (hs u hu).2.1 (hs v hv).2.1
      ((ht u hu).trans (ht v hv).symm) hlt
  apply pack (numerator H) (denominator H T) hr hrH (by positivity)
  · intro u hu
    obtain ⟨h₁,h₂,_⟩ := box (hs u hu).1 (show A u ≤ T by rw [← he u hu]; exact (hs u hu).2.1)
    exact ⟨h₁,h₂⟩
  · intro u hu v hv hne
    exact (lt_or_gt_of_ne ((hs u hu).1.distinct (hs v hv).1 hne)).imp
      (split u hu v hv) (split v hv u hu)

private theorem excess_le {n : ℕ} (hn : 0 < n) (hh : n ≤ H) : excess n ≤ H :=
  (Nat.le_of_dvd hn (excess_dvd n)).trans hh

theorem lattice_per_radical (hk : 0 < k) (hH : H ≤ L^k) (hK : 0 < K)
    (hr : 0 < R) (hrH : R ≤ H)
    (hs : ∀ u ∈ s, Valid H u ∧ Thin K u ∧ triple rho u = R) :
    s.card ≤ (divisorConstant ((k+1)*k)*L^2)^3 * (2*(4*K)*(H/R)) := by
  let T := supported k L R
  apply le_trans (b := (T ×ˢ (T ×ˢ T)).card * (2*(4*K)*(H/R)))
  · apply uniform_key (key excess)
    · intro u hu
      obtain ⟨h,_,he⟩ := hs u hu
      obtain ⟨a,b,c⟩ := triple_factors rho u
      rw [he] at a b c
      refine mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_supported hk (excess_pos h.pos) ((excess_le h.pos h.aH).trans hH) hr a
      · exact mem_supported hk (excess_pos h.bpos) ((excess_le h.bpos h.bH).trans hH) hr b
      · exact mem_supported hk (excess_pos h.cpos) ((excess_le h.cpos h.bound).trans hH) hr c
    · exact fun _ _ _ hsub ht => lattice_fiber hK hr hrH (fun u hu => hs u (hsub hu)) ht
  · simp only [card_product]
    apply Nat.mul_le_mul_right
    rw [show T.card*(T.card*T.card) = T.card^3 by ring]
    exact Nat.pow_le_pow_left (card_supported hk hr (hrH.trans hH)) _

theorem lattice_count (hk : 0 < k) (hH : H ≤ L^k) (hK : 0 < K)
    (hs : ∀ u ∈ s, Valid H u ∧ Thin K u ∧ triple rho u ≤ H) :
    s.card ≤ (divisorConstant ((k+1)*k)*L^2)^3 * (2*(4*K)) * (H*(divisorConstant k * L)) := by
  let T := (divisorConstant ((k+1)*k)*L^2)^3
  calc
    _ ≤ ∑ R ∈ Icc 1 H, T * (2*(4*K)*(H/R)) := by
      apply byKey (triple rho)
      · intro u hu
        obtain ⟨h,_,ht⟩ := hs u hu
        exact mem_Icc.mpr ⟨triple_pos h (fun _ => Nat.radical_pos _),ht⟩
      · intro R hr v hv he
        exact lattice_per_radical hk hH hK (mem_Icc.mp hr).1 (mem_Icc.mp hr).2
          fun u hu => ⟨(hs u (hv hu)).1,(hs u (hv hu)).2.1,he u hu⟩
    _ = T*(2*(4*K))*∑ R ∈ Icc 1 H, H/R := by rw [← mul_sum,← mul_sum,← mul_assoc T]
    _ ≤ _ := Nat.mul_le_mul_left _ (divisor_sum hk hH)

end TriangleCount

#print axioms TriangleCount.det_dvd
#print axioms TriangleCount.lattice_gap
#print axioms TriangleCount.lattice_fiber
#print axioms TriangleCount.lattice_count
