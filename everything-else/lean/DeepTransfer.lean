import TriangleStep
import PythagoreanABC

namespace ABCFanout.DeepTransfer
open UniqueFactorizationMonoid Iut.ProofWork.Pythagorean

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ

namespace Triple
def valid (t : Triple) := 0<t.x ∧ 0<t.y ∧ t.x.Coprime t.y ∧ t.x^2+t.y^2=t.z^2
def H (t : Triple) := t.z^2
noncomputable def R (t : Triple) := radical (t.x*t.y*t.z)
def diff (t : Triple) := max (t.x^2) (t.y^2) - min (t.x^2) (t.y^2)
def step (t : Triple) : Triple :=
  ⟨t.diff^2,4*t.x*t.y*t.z^2,t.z^4+4*t.x^2*t.y^2⟩
def atDepth (t : Triple) : ℕ → Triple
  | 0 => t
  | n+1 => (t.atDepth n).step

private theorem sorted {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y≤x) (cp : x.Coprime y) (tri : x^2+y^2=z^2) :
    let t : Triple := ⟨x,y,z⟩
    t.step.valid ∧ t.step.R ∣ t.R*t.diff*t.step.z ∧
      t.H*t.step.R ≤ t.step.H*t.R ∧ 2*t.step.H ≤ (2*t.H)^4 := by
  let d := x^2-y^2
  let Z := z^4+4*x^2*y^2
  have sq := Nat.pow_le_pow_left hxy 2
  have dif : y^2+d=x^2 := Nat.add_sub_of_le sq
  have perm : PythagoreanTriple (x:ℤ) (y:ℤ) (z:ℤ) := by
    simpa [PythagoreanTriple,pow_two] using (show (x:ℤ)^2+y^2=z^2 by exact_mod_cast tri)
  have parity := perm.even_odd_of_coprime (by exact cp)
  have parity' : x%2=0 ∧ y%2=1 ∨ x%2=1 ∧ y%2=0 := by exact_mod_cast parity
  have ev : 2 ∣ x*y := by
    apply Nat.dvd_of_mod_eq_zero
    rcases parity' with h|h <;> simp [Nat.mul_mod,h.1,h.2]
  have od : Odd d := by
    rw [Nat.odd_iff]
    have h := congrArg (fun n : ℕ => n%2) dif
    rcases parity' with e|e <;> simp [Nat.add_mod,Nat.pow_mod _ _ 2,e.1,e.2] at h <;> omega
  have dp := od.pos
  have zp : 0<z := by nlinarith [Nat.pow_pos hx (n:=2)]
  have Zp : 0<Z := by dsimp [Z]; positivity
  obtain ⟨k,hk⟩ := ev
  have facts := TriangleStep.step cp tri dif od (N:=k) (s:=1) (by simpa using hk)
  change (Triple.mk x y z).step.valid ∧ _
  simp only [step,diff,valid,R,H,max_eq_left sq,min_eq_right sq]
  change (0<d^2 ∧ 0<4*x*y*z^2 ∧ (d^2).Coprime (4*x*y*z^2) ∧ _) ∧ _
  refine ⟨⟨by positivity,by positivity,facts.2.2.1,facts.2.2.2.1⟩,?_⟩
  let A := x*y*z
  have Ap : 0<A := by dsimp [A]; positivity
  have divA : d^2*(4*x*y*z^2)*Z ∣ (A*d*Z)^3 := by
    refine ⟨k^2*z*d*Z^2,?_⟩
    dsimp [A]
    calc
      _ = (x*y)^3*z^3*d^3*Z^3 := by ring
      _ = _ := by linear_combination (z^3*d^3*Z^3*((x*y)^2+2*k*(x*y)))*hk
  have rd := (radical_dvd_radical divA (by positivity)).trans
    (by rw [radical_pow _ (by decide : 3≠0)])
  have price : radical (d^2*(4*x*y*z^2)*Z) ∣ radical A*d*Z := by
    exact rd.trans (radical_mul_dvd.trans (mul_dvd_mul
      (radical_mul_dvd.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self)) radical_dvd_self))
  have da : d≤z^2 := by omega
  have lower : z^2*d≤Z := by
    calc
      _ ≤ z^2*z^2 := Nat.mul_le_mul_left _ da
      _ ≤ _ := by dsimp [Z]; nlinarith
  have upper : Z≤2*z^4 := by dsimp [Z]; nlinarith [sq_nonneg ((x:ℤ)^2-y^2),congrArg (fun v : ℕ => v^2) tri]
  refine ⟨price,?_,?_⟩
  · have rp := Nat.le_of_dvd (by positivity : 0 < radical A*d*Z) price
    calc
      _ ≤ z^2*(radical A*d*Z) := Nat.mul_le_mul_left _ rp
      _ = (z^2*d)*(Z*radical A) := by ring
      _ ≤ Z*(Z*radical A) := Nat.mul_le_mul_right _ lower
      _ = _ := by ring
  · have hh := Nat.pow_le_pow_left upper 2
    change 2*Z^2 ≤ (2*z^2)^4
    nlinarith only [hh]

theorem one {t : Triple} (h : t.valid) :
    t.step.valid ∧ t.step.R ∣ t.R*t.diff*t.step.z ∧
    t.H*t.step.R≤t.step.H*t.R ∧ 2*t.step.H≤(2*t.H)^4 := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨hx,hy,cp,tr⟩ := h
  rcases le_total y x with h|h
  · exact sorted hx hy h cp tr
  · have q := sorted hy hx h cp.symm (by simpa [add_comm] using tr)
    simpa [step,diff,H,R,mul_comm,mul_left_comm,mul_assoc,max_comm,min_comm] using q

theorem depth {t : Triple} (h : t.valid) (j : ℕ) :
    (t.atDepth j).valid ∧ t.H*(t.atDepth j).R≤(t.atDepth j).H*t.R ∧
      2*(t.atDepth j).H≤(2*t.H)^(4^j) := by
  induction j with
  | zero => simp [atDepth,h]
  | succ j ih =>
    let u := t.atDepth j
    have hu : u.valid := ih.1
    have one := one hu
    have hp : 0<u.H := by
      obtain ⟨hx,hy,_,tr⟩ := hu
      unfold H; by_contra! hz; nlinarith
    refine ⟨one.1,?_,?_⟩
    · change t.H*u.step.R≤u.step.H*t.R
      apply Nat.le_of_mul_le_mul_left _ hp
      calc
        _ = t.H*(u.H*u.step.R) := by ring
        _ ≤ t.H*(u.step.H*u.R) := Nat.mul_le_mul_left _ one.2.2.1
        _ = u.step.H*(t.H*u.R) := by ring
        _ ≤ u.step.H*(u.H*t.R) := Nat.mul_le_mul_left _ ih.2.1
        _ = _ := by ring
    · exact one.2.2.2.trans ((Nat.pow_le_pow_left ih.2.2 4).trans_eq (by rw [←pow_mul,pow_succ]))

end Triple
#print axioms Triple.depth
def ImageABC (j : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ t : Triple, t.valid →
    ((t.atDepth j).H:ℝ) ≤ C*((t.atDepth j).R:ℝ)^(1+ε)

private theorem size {t : Triple} (h : t.valid) : 0 < t.H ∧ t.R≤t.H^2 := by
  obtain ⟨hx,hy,_,eq⟩ := h
  have zx : t.x ≤ t.z := by nlinarith
  have zy : t.y ≤ t.z := by nlinarith
  have zp : 0 < t.z := by omega
  refine ⟨by unfold Triple.H; positivity,?_⟩
  calc
    t.R ≤ t.x*t.y*t.z := Nat.radical_le_self_iff.mpr (by positivity)
    _ ≤ t.z*t.z*t.z := Nat.mul_le_mul_right _ (Nat.mul_le_mul zx zy)
    _ ≤ t.H^2 := by unfold Triple.H; nlinarith [Nat.pow_le_pow_right zp (by decide : 3≤4)]

/-- A target exponent decreasing with the actual depth needs only one constant. -/
theorem variable_depth (j : Triple → ℕ) (ε C : ℝ) (he : 0<ε) (hc : 0<C)
    (bound : ∀ t : Triple, t.valid →
      let u := t.atDepth (j t)
      (u.H:ℝ) ≤ C*(u.R:ℝ)^(1+ε/(2*(4:ℝ)^(j t)*(1+ε)))) :
    ∀ t : Triple, t.valid → (t.H:ℝ)≤ Real.exp ((1+ε)*Real.log C+ε*Real.log 2)*(t.R:ℝ)^(1+ε) := by
  intro t ht
  let u := t.atDepth (j t)
  let D : ℝ := 4^(j t)
  let δ := ε/(2*D*(1+ε))
  have Dp : 0<D := by dsimp [D]; positivity
  have dp : 0<δ := by dsimp [δ]; positivity
  have id : (1+ε)*(δ*(2*D))=ε := by dsimp [δ]; field_simp
  obtain ⟨hu,cross,upper⟩ := Triple.depth ht (j t)
  have th := (size ht).1
  obtain ⟨uh,rmax⟩ := size hu
  have tH : 0<(t.H:ℝ) := by exact_mod_cast th
  have uH : 0<(u.H:ℝ) := by exact_mod_cast uh
  have tR : 0<(t.R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have uR : 0<(u.R:ℝ) := by exact_mod_cast Nat.radical_pos _
  have c1 : (t.H:ℝ)*u.R≤u.H*(t.R:ℝ) := by exact_mod_cast cross
  have c2 : (u.R:ℝ)≤(u.H:ℝ)^2 := by exact_mod_cast rmax
  have c3 : (u.H:ℝ)≤(2*(t.H:ℝ))^(4^(j t) : ℕ) := by
    exact_mod_cast (show u.H≤(2*t.H)^(4^(j t)) by dsimp [u]; omega)
  have l1 := Real.log_le_log (mul_pos tH uR) c1
  rw [Real.log_mul tH.ne' uR.ne',Real.log_mul uH.ne' tR.ne'] at l1
  have l2 := Real.log_le_log uR c2
  rw [Real.log_pow] at l2
  have l3 := Real.log_le_log uH c3
  rw [Real.log_pow,Real.log_mul (by norm_num) tH.ne'] at l3
  push_cast at l3
  change _ ≤ D*(Real.log 2+_) at l3
  have c4 : (u.H:ℝ)≤C*(u.R:ℝ)^(1+δ) := bound t ht
  have l4 := Real.log_le_log uH c4
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos uR _).ne',Real.log_rpow uR] at l4
  have a : Real.log (t.H:ℝ) ≤ Real.log C+Real.log (t.R:ℝ)+δ*Real.log (u.R:ℝ) := by linarith
  have b : Real.log (u.R:ℝ)≤2*D*(Real.log 2+Real.log (t.H:ℝ)) := by norm_num1 at l2; linarith only [l2,l3]
  have c := mul_le_mul_of_nonneg_left (a.trans (add_le_add_right (mul_le_mul_of_nonneg_left b dp.le) _)) (show 0≤1+ε by linarith)
  have l : Real.log (t.H:ℝ) ≤ (1+ε)*Real.log C+ε*Real.log 2+(1+ε)*Real.log (t.R:ℝ) := by
    nlinarith only [c,congrArg (fun v : ℝ => v*(Real.log 2+Real.log (t.H:ℝ))) id]
  rw [←Real.log_le_log_iff tH (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos tR _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos tR _).ne',Real.log_exp,Real.log_rpow tR]
  exact l

theorem classicalABC_iff_image (j : ℕ) : Iut.ClassicalABC ↔ ImageABC j := by
  constructor
  · intro h ε he
    obtain ⟨C,hC⟩ := squareTripleABC_of_classicalABC h ε he
    refine ⟨C,fun t ht => ?_⟩
    obtain ⟨x,y,cp,tri⟩ := (Triple.depth ht j).1
    have := hC _ _ _ x y cp tri
    simpa [Triple.H,Triple.R] using this
  · intro h
    apply classicalABC_of_squareTripleABC
    intro ε he
    let δ := ε/(2*(4:ℝ)^j*(1+ε))
    have dp : 0<δ := by dsimp [δ]; positivity
    obtain ⟨C,hC⟩ := h δ dp
    let K := max 1 C
    have kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have v := variable_depth (fun _ => j) ε K he kp (fun t ht => (hC t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))
    refine ⟨Real.exp ((1+ε)*Real.log K+ε*Real.log 2),fun x y z hx hy cp eq => ?_⟩
    simpa [Triple.H,Triple.R] using v ⟨x,y,z⟩ ⟨hx,hy,cp,eq⟩

#print axioms variable_depth
#print axioms classicalABC_iff_image
end ABCFanout.DeepTransfer
