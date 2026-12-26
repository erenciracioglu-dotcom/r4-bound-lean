module

public import FourTermBound.DVDDInverse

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

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

variable {S : Finset (Fin (m+d))}

def plane (W : Fin (m+d) → Twin m d) (S : Finset (Fin (m+d))) :=
  Submodule.span ℝ {v | ∃ i, i ∉ S ∧ v = W i}

lemma mem_plane (W : Fin (m+d) → Twin m d) (hi : i ∉ S) : W i ∈ plane W S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

lemma coordinates_zero (hv : v ∈ plane W S) (hi : i ∈ S) : coordinates W v i = 0 := by
  let T := (LinearMap.proj i : Vec (m+d) →ₗ[ℝ] ℝ).comp (coordinates W)
  change v ∈ LinearMap.ker T
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨j,hj,rfl⟩
  exact coordinates_off W (show j ≠ i from fun e => hj (e.symm ▸ hi))

def discard (W : Fin (m+d) → Twin m d) (S : Finset (Fin (m+d))) :
    Twin m d →ₗ[ℝ] Vec d where
  toFun v := ∑ i ∈ S, coordinates W v i • (W i).2
  map_add' x y := by simp only [map_add,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_smul,
    RingHom.id_apply,smul_sum]

lemma discard_at (v : Twin m d) :
    discard W S v = ∑ i ∈ S, coordinates W v i • (W i).2 := rfl

lemma discard_zero (hv : v ∈ plane W S) : discard W S v = 0 := by
  rw [discard_at]
  exact sum_eq_zero fun i hi => by rw [coordinates_zero hv hi,zero_smul]

lemma reconstruct (h : vol W ≠ 0) (v : Twin m d)
    (hs : ∀ i ∈ S, (W i).1 = 0) :
    ∑ i ∈ Sᶜ, coordinates W v i • W i = (v.1,v.2-discard W S v) := by
  have he : (∑ i ∈ S, coordinates W v i • W i) = ((0:Vec m),discard W S v) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      apply sum_eq_zero
      intro i hi
      change coordinates W v i • (W i).1 = 0
      rw [hs i hi,smul_zero]
    rw [Prod.snd_sum]
    rfl
  have hh := sum_add_sum_compl S (fun i => coordinates W v i • W i)
  rw [he,← synth_at,synth_read h] at hh
  rw [eq_sub_of_add_eq' hh]
  exact Prod.ext (sub_zero _) rfl

lemma project_mem (h : vol W ≠ 0) (v : Twin m d)
    (hs : ∀ i ∈ S, (W i).1 = 0) :
    (v.1,v.2-discard W S v) ∈ plane W S := by
  rw [← reconstruct h v hs]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (mem_plane W (mem_compl.mp hi))

lemma plane_iff (h : vol W ≠ 0) (v : Twin m d)
    (hs : ∀ i ∈ S, (W i).1 = 0) : v ∈ plane W S ↔ discard W S v = 0 := by
  refine ⟨discard_zero,fun he => ?_⟩
  simpa only [he,sub_zero] using project_mem h v hs

end Volume

end DD
end FourTerm
