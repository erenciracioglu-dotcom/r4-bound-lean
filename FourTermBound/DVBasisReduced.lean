module

public import FourTermBound.DVBasisCode
public import FourTermBound.DVReindexCode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

open Grid Local DN.LiftLaw
attribute [local irreducible] B T E K rank
variable {p r : ℕ} {w : ℝ} {W : Kernel d}
  (F : System (perp W) n) (G : System F.core r)

local notation "v" => chartWidth (B p) w

lemma real_unit (i : Fin n) : basisVector i = point (unit i) := by
  funext j
  simp [basisVector,point,unit,apply_ite]

namespace System

def normalized (hd : r+n = d) (hb : 100 ≤ B p) (hs : (d:ℝ) ≤ B p) (hv : 0 < v) :
    Reduced p w W r (Fin n) where
  axes := F.axes G hv
  M := G.matrix v
  code := F.code G hv
  σ := F.scale v
  dim := by rw [Fintype.card_fin,hd]
  det := F.det G hv
  bound := by
    refine ⟨hv,one_le_exp (pow_nonneg (by linarith only [hb]) _),F.scale_lower hv,
      fun x hx i => ?_,fun i _ hx => F.normal i hx,fun i => ?_⟩
    · exact (F.real_bound G hv hx i).trans (cost_bound hb hs (by omega))
    exact (F.row_bound hv i).trans (mul_le_mul_of_nonneg_right
      (cost_bound hb hs (by omega)) (zero_le_one.trans (F.scale_lower hv i)))
  along i j := by
    rw [real_unit]
    apply (abs_coord _ _).trans
    change ‖G.embed v _‖ ≤ 2*v
    rw [G.embed_unit hv]
    linarith only [hv]
  across i hi j := by
    rw [real_unit]
    apply (mul_le_mul_of_nonneg_left (abs_coord _ _) (zero_le_one.trans (F.scale_lower hv i))).trans
    exact F.column_bound hv i ((show 2 ≤ exp (10*B p) by
      linarith only [hb,add_one_le_exp (10*B p)]).trans hi)

end System

theorem reduced (W : Kernel d) (hb : 100 ≤ B p) (hs : (d:ℝ) ≤ B p) (hv : 0 < v) :
    ∃ r n, Nonempty (Reduced p w W r (Fin n)) := by
  obtain ⟨n,r,hd,F,⟨G⟩⟩ := systems W
  exact ⟨r,n,⟨F.normalized G hd hb hs hv⟩⟩

theorem classified (W : Kernel d) (hb : 100 ≤ B p) (hs : (d:ℝ) ≤ B p) (hv : 0 < v) :
    ∃ r k o a l, Nonempty (Classified p w W r k o a l) := by
  obtain ⟨r,_,⟨R⟩⟩ := reduced W hb hs hv
  exact ⟨r,R.classify⟩

end Lattice
end DL
end FourTerm
