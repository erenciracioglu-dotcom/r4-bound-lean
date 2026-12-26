module

public import FourTermBound.DVMonoFaces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


/-- Coordinates for the real directions, including the normalization
by the chart width. The coordinate map is defined on the ambient space. -/
structure RealAxes (W : Kernel d) (γ : Type) where
  embed : (γ → ℝ) →ₗ[ℝ] Vec d
  inside : ∀ u, W.mem (embed u)
  coords : Vec d →ₗ[ℝ] (γ → ℝ)
  left : ∀ x, coords (embed x) = x
  right : ∀ x, W.mem x → embed (coords x) = x

namespace RealAxes
variable (S : RealAxes W γ)

def polarize (q : Mono n × γ → ℝ) : Space W (Var n) where
  val s t := S.embed (fun i => (if s=t then 2 else 1)*q (mon s t,i))
  property := by
    refine ⟨fun _ _ => S.inside _,?_⟩
    intro s t
    apply congrArg S.embed
    funext i
    rw [mon_sym]
    simp only [eq_comm (a:=s) (b:=t)]

lemma ordinary_polarize (q : Mono n × γ → ℝ) (m : Mono n) :
    ordinary (S.polarize q) m = S.embed (fun i => q (m,i)) := by
  funext k
  unfold ordinary polarize
  simp only [mon_restore]
  split
  · change S.embed ((2:ℝ) • (fun i => q (m,i))) k / 2 = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (by norm_num)]
  · simp

lemma ordinary_add (Y Z : Space W (Var n)) (m : Mono n) :
    ordinary (Y+Z) m = ordinary Y m + ordinary Z m := by
  funext k
  simp only [ordinary,Submodule.coe_add,Pi.add_apply]
  split <;> ring

def coordsAt (b : Vec d) (Y : Space W (Var n)) (p : Mono n × γ) :=
  S.coords (ordinary Y p.1 - (if p.1=mon none none then b else 0)) p.2

lemma translated (b : Vec d) (Y : Space W (Var n)) (q : Mono n × γ → ℝ) :
    S.coordsAt b (Y+S.polarize q) = S.coordsAt b Y+q := by
  funext p
  rw [coordsAt,ordinary_add,S.ordinary_polarize,add_sub_right_comm,map_add,S.left]
  rfl

lemma polarize_cont [Fintype γ] : Continuous (S.polarize (n:=n)) := by
  have hc := S.embed.continuous_of_finiteDimensional
  apply Continuous.subtype_mk
  apply continuous_pi
  intro s
  apply continuous_pi
  intro t
  exact hc.comp (by fun_prop)

end RealAxes
end DL
end FourTerm
