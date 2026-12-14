-- Distinguish the two presentations of the same cohomology group.
def asCoeffs {S : LogSch} {X : J ⥤ LogFam S} (Y : Cell J) (i : ℤ)
    (x : LogFam.hcell X Y i) : (LogFam.coeffs X).hcell Y i :=
  x

set_option maxHeartbeats 450000 in
lemma fromN_eq_open (x : (A.map X).HN i) :
    (A.map X).fromN i x = openClass X A i (asCoeffs A i (A.mapN X i x)) := by
  have h : openView X A i (asCoeffs A i (A.mapN X i x)) = Piece.pin X A i (Geo.N (Qpbar p)) x := rfl
  exact ((openClass_apply X A i (asCoeffs A i (A.mapN X i x))).trans
    (congrArg ((A.map X).fromN i) ((congrArg (Piece.pin X A i (Geo.N (Qpbar p))).symm h).trans
      ((Piece.pin X A i (Geo.N (Qpbar p))).symm_apply_apply x)))).symm
