module

public import FourTermBound.DVDCShiftGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

def lmap (T : G × G ≃+ G × G) := (AddMonoidHom.fst G G).comp T.toAddMonoidHom
def rmap (T : G × G ≃+ G × G) := (AddMonoidHom.snd G G).comp T.toAddMonoidHom

structure Frame (T : G × G ≃+ G × G) : Prop where
  first : Separated (lmap T)
  last : Separated (rmap T)

def cell (T : G × G ≃+ G × G) (d : Bool) (f g : G → ℝ) (x y : G) :=
  coupled d (f (T (x,y)).1) (g (T (x,y)).2)

lemma Frame.grid (h : Frame T) (d : Bool) (f g : G → ℝ) (q : ℕ) :
    rect q (cell T d f g) ≤ (DC.grid q d f + DC.grid q d g)/2 := by
  have he (X Y : Fin q → G) := coupled_bound d
    (array (lmap T) f X Y) (array (rmap T) g X Y)
  have hk := av_mono (fun X => av_mono (he X))
  simp only [div_eq_mul_inv,av_add,av_right,h.first.energy,h.last.energy] at hk
  unfold cell
  rw [add_roots q T (fun z => coupled d (f z.1) (g z.2)),div_eq_mul_inv]
  have hr (X Y : Fin q → G) :
      av (fun z => ∏ i : Cells q, coupled d (f (z + T (X i.1,Y i.2)).1)
        (g (z + T (X i.1,Y i.2)).2)) =
      av (fun x => av (fun y => ∏ i, coupled d
        (array (lmap T) f X Y x i) (array (rmap T) g X Y y i))) := av_pair _
  simp_rw [hr]
  exact hk

structure Control (q : ℕ) (c : ℝ) (f : G → ℝ) : Prop extends Suitable q c f where
  lower : 2-c ≤ av f
  grids : ∀ d, grid q d f ≤ ((c^q)^2)^q

theorem Frame.bound (h : Frame T) (hq : 0 < q) (he : Even q) (hc : 1 ≤ c)
    (ha : Control q c a) (hb : Control q c b) (hf : Control q c f) (hg : Control q c g)
    (d : Bool) :
    av (fun x => av (fun y => a x * (b y * cell T d f g x y))) ≤ c^6 := by
  have hh : rect q (cell T d f g) ≤ ((c^q)^2)^q :=
    (h.grid d f g q).trans (by linarith only [hf.grids d,hg.grids d])
  simp only [av_mul]
  exact (le_abs_self _).trans (two_pivots hq he hc ha.toSuitable hb.toSuitable hh)

end DC
end FourTerm
