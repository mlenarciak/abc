import LegCost

/-!
# An effective congruence on the designated leg

Let L = lcm(1,...,M). Take exponent 2L, then any even exponent 2k.
In the resulting triple L divides y. The multiplier 16 k L bounds
the entire loss in the quotient of the squared hypotenuse by the radical.
-/

namespace TriangleArticle.Prescribed

variable {X Y Z r s x y z k a b M T : ℕ}

def period (T : ℕ) := (Finset.Icc 1 T).lcm id

theorem period_pos (T : ℕ) : 0 < period T := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hi).1

theorem dvd_period (hp : 0 < a) (ht : a ≤ T) : a ∣ period T :=
  Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp,ht⟩)

theorem le_period (T : ℕ) : T ≤ period T := by
  rcases Nat.eq_zero_or_pos T with h|h
  · omega
  · exact Nat.le_of_dvd (period_pos _) (dvd_period h le_rfl)

private theorem stable {A : Type*} [Monoid A] (u : A) (ha : a ≤ M)
    (hb : 0 < b) (hb' : b ≤ M) (he : u^a = u^(a+b)) :
    u^(period M) * u^(period M) = u^(period M) := by
  have move (t : ℕ) (ht : a ≤ t) : u^(t+b) = u^t := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show a+v+b=a+b+v by omega,pow_add _ (a+b),← he,pow_add]
  have jump (i : ℕ) : u^((period M)+b*i) = u^(period M) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc,move _ (by have := le_period M; omega),ih]
  obtain ⟨i,hi⟩ := dvd_period hb hb'
  simpa only [← hi, pow_add] using jump i

/-- Uniform idempotent powers on the full residue ring, including nonunits. -/
theorem idem (hM : 0 < M) (ht : M ≤ T) (u : ZMod M) :
    u^(period T) * u^(period T) = u^(period T) := by
  letI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (M+1) => u^a.val) (by rw [ZMod.card,Fintype.card_fin]; omega)
  have aux (a b : Fin (M+1)) (h : a.val < b.val) (eq : u^a.val = u^b.val) :
      u^(period T) * u^(period T) = u^(period T) := by
    exact stable (a:=a.val) (b:=b.val-a.val) u (by omega) (by omega) (by omega)
      (by rw [Nat.add_sub_of_le h.le]; exact eq)
  by_cases h : i.val < j.val
  · exact aux i j h he
  · exact aux j i (by omega) he.symm

theorem prepared (hM : 0 < M) (ht' : M ≤ T) (g : Image (period T) r s x y z) : M ∣ 2*y*z := by
  let h := (period T)
  have hu : r^(2*h) = 2*y+s^(2*h) := by
    unfold h; rw [← g.add,g.sub]; ring
  have he : r^(2*h)*(r*s)^h = 2*y*z+s^(2*h)*(r*s)^h := by
    rw [hu,g.leg]; unfold h; ring
  have ht := congrArg (fun t : ℕ => (t:ZMod M)) he
  push_cast at ht
  have left : (r:ZMod M)^(2*h)*((r:ZMod M)*s)^h = (r:ZMod M)^h*s^h := by
    rw [mul_pow,← mul_assoc, Nat.mul_comm 2 h,pow_mul,pow_two,idem hM ht',idem hM ht']
  have right : (s:ZMod M)^(2*h)*((r:ZMod M)*s)^h = (r:ZMod M)^h*s^h := by
    rw [mul_pow,mul_left_comm,Nat.mul_comm 2 h,pow_mul,pow_two,idem hM ht',idem hM ht']
  rw [left,right] at ht
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  exact add_right_cancel (ht.symm.trans (zero_add _).symm)

def loss (M k : ℕ) := 16*k*(period M)
def degree (M k : ℕ) := (2*(period M)+1)*(2*k)

/-- The extra divisibility before taking the final power applies at every
intermediate exponent. This is stronger than period M ∣ y alone. -/
def Aligned (M r s : ℕ) : Prop := 2 * period M ∣ r^2-s^2

theorem Aligned.divides (hp : Aligned M r s) (h : Pair r s) (g : Image k r s x y z) :
    period M ∣ y := by
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  have he := geom_sum₂_mul_of_ge (Nat.pow_le_pow_left h.lt.le 2) k
  rw [← pow_mul,← pow_mul,show r^(2*k)-s^(2*k)=2*y by
    have := g.add
    have := g.sub
    omega] at he
  rw [← he]
  exact dvd_mul_of_dvd_right hp _

def Restricted (M k x y z : ℕ) : Prop :=
  period M ∣ y ∧ ∃ r s, Pair r s ∧ Image k r s x y z ∧ Aligned M r s

theorem Restricted.fam (h : Restricted M k x y z) : Family x y z := by
  obtain ⟨_,_,_,_,g,_⟩ := h
  exact g.fam

theorem Restricted.diagonal (h : Restricted M k x y z) :
    6 ∣ y ∧ ∃ w, Odd w ∧ ¬3 ∣ w ∧ x^2-y^2=w^(2*k) := by
  obtain ⟨_,r,s,p,g,_⟩ := h
  have := g.fam.three
  have := g.even
  refine ⟨by omega,r*s,p.rodd.mul p.sodd,
    fun he => (Nat.prime_three.dvd_mul.mp he).elim p.r3 p.s3,?_⟩
  rw [← g.fam.eq,Nat.add_sub_cancel_left,g.leg,← pow_mul,Nat.mul_comm k]

theorem transfer (M : ℕ) (f : Family X Y Z) (hk : 0 < k) :
    ∃ x y z, Restricted M k x y z ∧
      X^2 * R x y z ≤ loss M k * x^2 * R X Y Z ∧ X ≤ x ∧ x ≤ (2*X)^(degree M k) ∧
      x ≤ (2*(2*X)^(2*period M))^(2*k) := by
  obtain ⟨r,s,l⟩ := legs f
  obtain ⟨a,b,c,g⟩ := l.toPair.image (period_pos M)
  obtain ⟨t,u,m⟩ := legs g.fam
  obtain ⟨x,y,z,j⟩ := m.toPair.image hk
  obtain ⟨h₁,h₂,h₃⟩ := l.cost f g (period_pos M)
  obtain ⟨h₄,h₅,h₆⟩ := m.cost g.fam j hk
  have hd : period M ∣ 2*b*c := by
    apply Finset.lcm_dvd
    intro w hw
    obtain ⟨hw1,hw2⟩ := Finset.mem_Icc.mp hw
    exact prepared hw1 hw2 g
  have hr : Aligned M t u := by
    unfold Aligned
    rw [m.diff,Nat.add_sub_cancel_left,show 4*b*c=2*(2*b*c) by ring]
    exact Nat.mul_dvd_mul_left _ hd
  refine ⟨x,y,z,⟨hd.trans (m.divides j),t,u,m.toPair,j,hr⟩,?_,h₂.trans h₅,?_,?_⟩
  · have ha := g.fam.pos
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    calc
      _ = X^2*(a^2 * R x y z) := by ring
      _ ≤ X^2*(4*k*x^2 * R a b c) := Nat.mul_le_mul_left _ h₄
      _ = 4*k*x^2*(X^2 * R a b c) := by ring
      _ ≤ 4*k*x^2*(4*(period M)*a^2*R X Y Z) := Nat.mul_le_mul_left _ h₁
      _ = _ := by unfold loss; ring
  · unfold degree
    rw [pow_mul]
    apply h₆.trans
    apply Nat.pow_le_pow_left
    rw [pow_succ']
    exact Nat.mul_le_mul (by have := f.pos; omega) h₃
  · exact h₆.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h₃) _)

end TriangleArticle.Prescribed

#print axioms TriangleArticle.Prescribed.idem
#print axioms TriangleArticle.Prescribed.prepared
#print axioms TriangleArticle.Prescribed.Restricted.diagonal
#print axioms TriangleArticle.Prescribed.transfer
#print axioms TriangleArticle.Prescribed.Aligned.divides
