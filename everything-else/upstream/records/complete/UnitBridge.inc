-- Commute the transport in logTruncate with evaluation before
-- specializing the series and the global symbol.
private lemma cast_eval_H {J : Type*} [Category* J] {P P' Q Q' : Series.{0} J}
    (e : P = P') (d : Q = Q') (f : P'.Map Q') (g : P.Map Q) (hg : HEq g f)
    (L : ℕ) (B : J) (i : ℤ)
    (x : ((P L).obj (op B)).H i)
    (x' : ((P' L).obj (op B)).H i) (hx : HEq x x') :
    HEq (((g L).app (op B)).H i x)
      (((f L).app (op B)).H i x') := by
  subst P'
  subst Q'
  cases eq_of_heq hg
  cases eq_of_heq hx
  rfl

universe u

private theorem transport_heq {A B : Sort u} (e : A = B) (x : B) : HEq (Eq.mpr e x) x := by
  subst B
  rfl

private theorem truncate_heq : HEq (logTruncate p) (snTruncate p) :=
  transport_heq (congrArg (fun F : Series.{0} (Sn p) => F.Map (ΩSeries p))
    (logSeries_eq p)) (snTruncate p)

private theorem symbol_heq : HEq (logClass B hy) (B.family.diff.symbol hy) := HEq.rfl

set_option maxHeartbeats 1500000 in
private lemma log_phi (i : ℤ)
    (x : ((LogSeries p L).obj (op B)).H i)
    (x' : (((Ωc p).rg L).obj (op B)).H i) (hx : HEq x x') :
    HEq ((((logTruncate p L).app (op B)).H i) x)
      ((((snTruncate p L).app (op B)).H i) x') :=
  cast_eval_H (logSeries_eq p) (rfl : ΩSeries p = ΩSeries p) (snTruncate p) (logTruncate p)
    truncate_heq L B i x x' hx

set_option maxHeartbeats 1500000 in
private lemma log_symbol_trunc :
    HEq ((((logTruncate p L).app (op B)).H 1) (logClass B hy))
      ((((snTruncate p L).app (op B)).H 1) (B.family.diff.symbol hy)) :=
  log_phi L B 1 (logClass B hy) (B.family.diff.symbol hy) (symbol_heq B hy)

set_option maxHeartbeats 1500000 in
private lemma link_symbol :
    HEq ((((snTruncate p L).app (op B)).H 1) (B.family.diff.symbol hy))
      (here B 1 ((snOmega p).toTrunc L) (logClass B hy)) :=
  HEq.rfl

set_option maxHeartbeats 1500000 in
private lemma sn_matches_cast :
    HEq (here B 1 (snBasic p L) ((snChart p).symbol L B y))
      ((((logTruncate p L).app (op B)).H 1) (logClass B hy)) :=
  (heq_of_eq (sn_matches L B hy)).trans
    ((log_symbol_trunc L B hy).trans (link_symbol L B hy)).symm

set_option maxHeartbeats 1500000 in
private lemma witness_single_heq (i : ℤ) (L : ℕ)
    (x : ((Log (Qpbar p)).obj (op B)).H i)
    (z : ((SSeries p L).obj (op B)).H i)
    (a : (A p L).hcell (single B.U) i)
    (e : HEq (here B i (snBasic p L) z) ((((logTruncate p L).app (op B)).H i) x))
    (d : here B i (sn p L) z = (R p L).hSingle B.U i ((loc p L).hcell _ i a))
    {t} (h : Stamp p L _ i a t) :
    Witness p L _ i (singleFromLog i B x) (PP.pay L t) :=
  witness_single B i L x z a (eq_of_heq e) d h

set_option maxHeartbeats 1000000 in
lemma witness_unit {e : Cyclo p (O p)} {κ : (single B.U).ETZ p 1}
    (hk : MatchesKummer b e κ) :
    Witness p L _ 1 (B.U.dlogD b)
      (PP.pay L ((-PD.t L ⊤ e) ⊗ₜ[ℤ_[p]] κ)) := by
  obtain ⟨y, hy, he⟩ := (SnPair.extend_unit B B.logJ.hom rfl b).exists
  rw [← logClass_deRham B b hy he]
  exact witness_single_heq B 1 L _ _ _ (sn_matches_cast L B hy)
    ((sn_symbol L B b hy he).trans (loc_arithClass L b).symm)
    (stamp_arithClass L b hk)
