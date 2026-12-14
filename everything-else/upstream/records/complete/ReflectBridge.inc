-- Distinguish the two presentations of the same cohomology group.
def asCoeffs {S : LogSch} {X : J ⥤ LogFam S} (Y : Cell J) (i : ℤ)
    (x : LogFam.hcell X Y i) : (LogFam.coeffs X).hcell Y i :=
  x

set_option maxHeartbeats 450000 in
lemma openClass_mapN (Y : Cell J) (i : ℤ) (x : (Y.map Z).HN i) :
    openClass Z Y i (asCoeffs Y i (Y.mapN Z i x)) = (Y.map Z).fromN i x := by
  have h : openView Z Y i (asCoeffs Y i (Y.mapN Z i x)) =
      Piece.pin Z Y i (Geo.N (Qpbar p)) x := rfl
  exact (openClass_apply Z Y i (asCoeffs Y i (Y.mapN Z i x))).trans
    (congrArg ((Y.map Z).fromN i) ((congrArg (Piece.pin Z Y i (Geo.N (Qpbar p))).symm h).trans
      ((Piece.pin Z Y i (Geo.N (Qpbar p))).symm_apply_apply x)))


variable {j : spaceOf (fam Z) ⟶ plain M}
  (h : SchemeU.Over M (fam Z) (ident _) σ j) (e : generify α = σ)

include h e in
lemma overModel : OverModel (SchemeU.chart M) α (toLog j) := by
  intro i
  rw [geom_chart, e]
  exact (h i).trans (congrArg (_ ≫ ·) (Category.id_comp _))

lemma agrees {m : ℕ} (r : Ready (fam Z) m) (Y : Cell J) (i : ℤ)
    (y : (u M m).hcell Y i) :
    (overModel h e).Agrees (permits_units Z) m (ChartModel.wrapped h r Y i y) y := by
  subst σ
  change Matches (permits_units Z) (ChartModel.wrapped h r Y i y)
    (((overModel h rfl).gen m).hcell Y i y)
  erw [ChartModel.wrapped_apply, Over.pullD, CDGACoeffs.Map.hcell_post]
  exact Matches.full (permits_units Z) (r.level (ident _)) _

set_option maxHeartbeats 1200000 in
include e in
lemma ticket (pp : PP) [pp.Model] {m : ℕ} (r : Ready (fam Z) m)
    (hs : ∀ i, Smooth (Z.obj i).π) (hp : ∀ i, IsProjective (Z.obj i).π)
    {l : LogCenters (Z ⋙ arith p) .small (totalLog (fam M))}
    (hl : OverCenter (SchemeU.chart M) α l) (sq : ∀ i, j.app i = l.inc i)
    {Y : Cell J} {i : ℤ} {x : (Y.map Z).HN i} {y : (u M m).hcell Y i}
    (hx : Y.mapN Z i x = ChartModel.wrapped h r Y i y) :
    Ticket pp m hl ((Y.map Z).fromN i x) y := by
  have ht : Ticket pp m hl (openClass Z Y i (asCoeffs Y i (ChartModel.wrapped h r Y i y))) y :=
    pp.ticket (m := toLog j) hs hp sq hl (agrees h e r Y i y)
  have he := (openClass_mapN Y i x).symm.trans (congrArg (fun z => openClass Z Y i (asCoeffs Y i z)) hx)
  exact he.symm ▸ ht
