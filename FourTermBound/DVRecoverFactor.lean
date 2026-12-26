module

public import FourTermBound.DVSplitRows
public import FourTermBound.DVModePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DH.Block
namespace Split
variable (G : Law d 1) (W : Law f 1)

open ScalarPartner
variable {F : Test d k} {H : Test f 1} {v : Pt 1} {V : Vec f → ℂ}

open DI.Sample
variable {g : Orbit J.n d k} {h : Orbit n f 1} {P : DI.Sample.Path n J.n}
  {R : Finset (Pt (d+f))}

lemma iso (h : Orbit n f 1)
    (he : ∀ x y, x ∈ Signal.nullspace R → y ∈ Signal.nullspace R →
      (law F u H v).cross x y 0 = 0) :
    (character H.G v h).Isotropic u F.G (rows d f R) := by
  change ∀ x y : Twin d f, vanishes (rows d f R) x → vanishes (rows d f R) y →
    (character H.G v h).formSum u F.G x y = 0
  intro x y hx hy
  have ha := (null (Fin.append x.1 x.2) (R:=R)).mp (by rw [recover]; exact hx)
  have hb := (null (Fin.append y.1 y.2) (R:=R)).mp (by rw [recover]; exact hy)
  have hc := he _ _ ha hb
  rw [law,direct_cross,recover,recover,projected_cross] at hc
  exact hc

lemma residual_eq (h : Orbit n f 1) (e a r : Vec (d+f)) :
    correction (law F u H v) e a r 0 =
      (character H.G v h).residual u F.G (pair e) (pair a) (pair r) := by
  simp only [law,correction,ScalarPartner.residual,character,DJ.char_add,Pi.add_apply,
    direct_cross,projected_cross]
  change _ + _ + (_ + _) =
    rowValue u (F.G.cross (pair e).1 (pair (a+r)).1) +
    rowValue u (F.G.cross (pair a).1 (pair r).1) +
    (rowValue v (H.G.cross (pair e).2 (pair (a+r)).2) +
    rowValue v (H.G.cross (pair a).2 (pair r).2))
  abel

theorem return_factor (E : Output J (law F u H v) (slope g h P) (phase g h P u v) L) :
    Nonempty ((character H.G v h).Factor u F.G J L P g) := by
  refine ⟨⟨rows d f E.R,rows_low E.low,iso h E.iso,division E,fits E,
    E.z,E.t,E.zs,E.tr,E.zp,E.tp,fun y => ?_⟩⟩
  have he := E.equation y
  rw [phase_high,residual_eq h] at he
  erw [fast_split E y] at he
  exact he

end Split

end DD
end FourTerm
