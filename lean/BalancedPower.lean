import PowerPairs

namespace ABCFanout.BalancedPower
open UniqueFactorizationMonoid Iut PowerPairs

/-- Both output summands reach the integer threshold c^(m-1) once c≥2^m. -/
theorem balanced_sides {c u m : ℕ} (h : u < c) (half : c ≤ 2*u) (hm : 0 < m) :
    c^(m-1) ≤ c^m-u^m ∧ c^m ≤ 2^m*u^m ∧ (2^m ≤ c → c^(m-1) ≤ u^m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one]
  have low : c^k + u^(k+1) ≤ c^(k+1) := by
    calc
      _ = c^k + u^k*u := by rw [pow_succ]
      _ ≤ c^k + c^k*u := Nat.add_le_add_left (Nat.mul_le_mul_right u (Nat.pow_le_pow_left h.le k)) _
      _ = c^k*(u+1) := by ring
      _ ≤ c^k*c := Nat.mul_le_mul_left _ h
      _ = _ := (pow_succ _ _).symm
  have high := Nat.pow_le_pow_left half (k+1)
  rw [mul_pow] at high
  refine ⟨by change c^k ≤ c^(k+1)-u^(k+1); omega,high,?_⟩
  intro size
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(k+1))).mp
  calc
    _ ≤ c*c^k := Nat.mul_le_mul_right _ size
    _ = c^(k+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := high

/-- Integer formulation of X,Y ≥ Z^(1−1/m), valid at every positive height. -/
def BalancedABC (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ X Y Z : ℕ, 0 < X → 0 < Y → X.Coprime Y →
    X+Y=Z → Z^(m-1) ≤ X^m → Z^(m-1) ≤ Y^m →
    (Z:ℝ) ≤ K*((radical (X*Y*Z):ℕ):ℝ)^(1+δ)

theorem classicalABC_of_balanced {m : ℕ} (hm : 2≤m) (H : BalancedABC m) : ClassicalABC := by
  intro ε he
  let M : ℝ := m
  have mp : 0<M := by dsimp [M]; exact_mod_cast (show 0<m by omega)
  have mle : 1≤M := by dsimp [M]; exact_mod_cast (show 1≤m by omega)
  let d := M+(M-1)*ε
  have dp : 0<d := add_pos_of_pos_of_nonneg mp (mul_nonneg (by linarith) he.le)
  let δ := ε/d
  let t := d/M
  have dt : 0<δ := div_pos he dp
  have tt : 0<t := div_pos dp mp
  have e1 : (1+δ)*t=1+ε := by dsimp only [δ,t]; field_simp [dp.ne',mp.ne']; dsimp [d]; ring
  have e2 : (M-(M-1)*(1+δ))*t=1 := by dsimp only [δ,t]; field_simp [dp.ne',mp.ne']; dsimp [d]; ring
  obtain ⟨K0,KH⟩ := H δ dt
  let K := max 1 K0
  have kp : 0<K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := max ((2:ℝ)^m) (Real.exp (t*(Real.log K+(1+δ)*Real.log M)))
  refine ⟨C,fun a b c ha hb cp hs => ?_⟩
  suffices ordered : ∀ a b : ℕ, 0<a → 0<b → a.Coprime b → a+b=c → a≤b →
      (c:ℝ) ≤ C*((radical (a*b*c):ℕ):ℝ)^(1+ε) by
    rcases le_total a b with hab|hba
    · exact ordered a b ha hb cp hs hab
    · simpa only [Nat.mul_comm b a] using ordered b a hb ha cp.symm (by omega) hba
  intro a b ha hb cp hs hab
  have half : c≤2*b := by omega
  have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have acp : b.Coprime c := by simpa [←hs] using cp.symm
  let R : ℝ := ((radical (a*b*c):ℕ):ℝ)
  let S : ℝ := ((radical (b^m*(c^m-b^m)*c^m):ℕ):ℝ)
  have rp : 0<R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have sp : 0<S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
  have rad := radical_bound (m:=m) (by omega : b<c) hb (by omega)
  rw [show c-b=a by omega, Nat.mul_comm b a] at rad
  have cap : S ≤ M*(c:ℝ)^(m-1)*R := by dsimp [S,R,M]; exact_mod_cast rad
  by_cases size : 2^m ≤ c
  swap
  · have csmall : (c:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast le_of_not_ge size
    have rone : 1 ≤ R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
    have rr := Real.one_le_rpow rone (show 0 ≤ 1+ε by linarith)
    exact csmall.trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      (show 0 ≤ C from (by positivity : 0 ≤ (2:ℝ)^m).trans (le_max_left _ _)) rr))
  have side := balanced_sides (by omega : b<c) half (by omega : 0<m)
  have primitive := powered_primitive (m:=m) (by omega : b<c) hb acp (by omega)
  have boundX : (c^m)^(m-1) ≤ (b^m)^m := by
    rw [←pow_mul, Nat.mul_comm m (m-1),pow_mul]
    exact Nat.pow_le_pow_left (side.2.2 size) m
  have boundY : (c^m)^(m-1) ≤ (c^m-b^m)^m := by
    rw [←pow_mul, Nat.mul_comm m (m-1),pow_mul]
    exact Nat.pow_le_pow_left side.1 m
  have raw : (c:ℝ)^m ≤ K*(M*(c:ℝ)^(m-1)*R)^(1+δ) := calc
    _ ≤ K0*S^(1+δ) := by exact_mod_cast KH _ _ _ primitive.1 primitive.2.1 primitive.2.2.1 primitive.2.2.2 boundX boundY
    _ ≤ K*S^(1+δ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg sp.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow sp.le cap (by linarith)) kp.le
  have L := Real.log_le_log (pow_pos hc _) raw
  rw [Real.log_pow,Real.log_mul kp.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity),Real.log_mul (by positivity) rp.ne',
    Real.log_mul mp.ne' (pow_ne_zero _ hc.ne'),Real.log_pow,Nat.cast_sub (by omega : 1≤m),
    Nat.cast_one] at L
  change M*Real.log c ≤ _ at L
  change _ ≤ Real.log K+(1+δ)*(Real.log M+(M-1)*Real.log c+Real.log R) at L
  have balance : (M-(M-1)*(1+δ))*Real.log c ≤ Real.log K+(1+δ)*Real.log M+(1+δ)*Real.log R := by
    linarith only [L]
  have scaled := mul_le_mul_of_nonneg_right balance tt.le
  rw [mul_right_comm _ (Real.log c),e2,one_mul] at scaled
  have conclusion : Real.log c ≤ t*(Real.log K+(1+δ)*Real.log M)+(1+ε)*Real.log R := by
    calc
      _ ≤ _ := scaled
      _ = _ := by rw [add_mul,mul_right_comm (1+δ),e1]; ring
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg rp.le _))
  rw [←Real.log_le_log_iff hc (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos rp _)),
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos rp _).ne',Real.log_exp,Real.log_rpow rp]
  exact conclusion

theorem balanced_iff_integer {m : ℕ} (hm : 2 ≤ m) : BalancedABC m ↔ ClassicalABCInt := by
  refine ⟨fun h => classicalABCInt_of_nat (classicalABC_of_balanced hm h),?_⟩
  intro hi δ hd
  obtain ⟨K,hK⟩ := classicalABC_of_int hi δ hd
  exact ⟨K,fun X Y Z hX hY cp hs _ _ => hK X Y Z hX hY cp hs⟩

/-- Ratio of output height to output radical loses at most the degree. -/
theorem radical_loss {u c m : ℕ} (hu : 0 < u) (h : u < c) (hm : 0 < m) :
    (c:ℝ)/((radical (u*(c-u)*c):ℕ):ℝ) ≤
    m*((c:ℝ)^m/((radical (u^m*(c^m-u^m)*c^m):ℕ):ℝ)) := by
  have bound := radical_bound h hu hm
  let R : ℝ := ((radical (u*(c-u)*c):ℕ):ℝ)
  let S : ℝ := ((radical (u^m*(c^m-u^m)*c^m):ℕ):ℝ)
  have r : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have s : 0 < S := by dsimp [S]; exact_mod_cast Nat.radical_pos _
  have e : S ≤ (m:ℝ)*(c:ℝ)^(m-1)*R := by dsimp [S,R]; exact_mod_cast bound
  change (c:ℝ)/R ≤ m*((c:ℝ)^m/S)
  rw [←mul_div_assoc,div_le_div_iff₀ r s]
  have z : (c:ℝ)^(m-1)*(c:ℝ)=(c:ℝ)^m := by rw [←pow_succ]; congr 1; omega
  calc
    _ ≤ (c:ℝ)*((m:ℝ)*(c:ℝ)^(m-1)*R) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by rw [←z]; ring

#print axioms balanced_iff_integer
#print axioms radical_loss
#print axioms balanced_sides
#print axioms classicalABC_of_balanced
end ABCFanout.BalancedPower
