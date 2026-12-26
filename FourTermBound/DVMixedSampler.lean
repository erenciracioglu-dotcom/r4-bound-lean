module

public import FourTermBound.DVMockRefresh
public import FourTermBound.DVDNMixedHaar

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

variable {L' : A.Coeff}

variable (hd : H.Rows)

open Function Sheet
variable (a₀ : Fin (rank p)) (b₀ : Fin (width p))

variable [NeZero q]
include call

lemma left_equal (r : γ) (g : DQ.Random.Cube q A.a (rank p) (width p) → ℝ) :
    (H.residues call q).apply g =
    (H.residues call q).apply (fun X =>
      avg univ (fun x => g (put X (H.indexEquiv (.inl r),a₀,b₀) x))) := by
  rw [residues,Rule.joint_apply,Rule.joint_apply]
  refine Rule.congr _ fun s _ => ?_
  have he := Rule.uniform_update (crossPair call A a₀ b₀,r)
    (fun u => g (H.mock call s u))
  simp_rw [H.left_refresh call] at he
  exact he

variable (hD : J.D.Clear)
include hD

lemma right_equal (r : β) (g : DQ.Random.Cube q A.a (rank p) (width p) → ℝ) :
    (H.residues call q).apply g =
    (H.residues call q).apply (fun X => (Bump.law (depth_pos call (H.large.lower r))).apply
      (fun x => g (put X (H.indexEquiv (.inr r),a₀,b₀) x))) := by
  rw [residues,Rule.joint_apply,Rule.joint_apply]
  refine (H.large.entry_exchange call r a₀ b₀ hD _).trans ?_
  refine Rule.congr _ fun s _ => ?_
  simp_rw [H.right_refresh call]
  exact (Bump.law (depth_pos call (H.large.lower r))).avg_comm univ
    (fun (u : Mono A.total × γ → ZMod q) (x : ℤ) => g (put (H.mock call s u)
    (H.indexEquiv (.inr r),a₀,b₀) (x:ZMod q)))

theorem independent_residues : Sheet.Independent (T p) (H.residues call q) := by
  rintro ⟨i,j,k⟩
  obtain ⟨r,rfl⟩ := H.indexEquiv.surjective i
  rcases r with r|r
  · exact ⟨avg univ,Or.inl rfl,H.left_equal call j k r⟩
  exact ⟨fun g => (Bump.law (depth_pos call (H.large.lower r))).apply (fun x => g x),
    Or.inr ⟨_,depth_pos call (H.large.lower r),depth_large call (H.large.lower r),fun _ => rfl⟩,
    H.right_equal call j k hD r⟩

include hc hd

theorem sampler_mixed : (H.sampler call hc hd).Mixed call := by
  intro q hq _
  exact ⟨_,H.independent_residues call hD,H.mock_mean call hc hd⟩

theorem sampler_rank :
    ((H.sampler call hc hd).law call).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  (H.sampler call hc hd).rank_bound call (H.sampler_mixed call hc hd hD)

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
