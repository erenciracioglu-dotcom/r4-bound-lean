module

public import FourTermBound.DVMonoFaces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM DM.Cube Grid
variable {d n j : ℕ} {W : Kernel d}

open FiberSum.Cover
variable {X : Table n j}

variable {l a : ℕ} {e : Fin l → Fin n}

def renamed (e : Fin l → Fin n) (m : Mono l) : Mono n :=
  mon (m.val.1.map e) (m.val.2.map e)

lemma renamed_inj (he : Function.Injective e) : Function.Injective (renamed e) := by
  have hin : Function.Injective (Option.map e) := by
    intro u v h
    cases u <;> cases v <;> simp_all [he.eq_iff]
  intro m t h
  rcases mon_eq h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext (hin h₁) (hin h₂))
  rw [← mon_restore m,hin h₁,hin h₂,mon_sym,mon_restore]

def extendWord (e : Fin l → Fin n) (x : Mono l → ℤ) :=
  ∑ m, x m • unitAt (renamed e m)

lemma extend_read (he : Function.Injective e) (x : Mono l → ℤ) (k : Mono l) :
    extendWord e x (renamed e k) = x k := by
  simp only [extendWord,Finset.sum_apply,Pi.smul_apply]
  simp [unitAt,(renamed_inj he).eq_iff]

lemma extend_inj (he : Function.Injective e) : Function.Injective (extendWord e) := by
  intro x y h
  funext k
  rw [← extend_read he x k,h,extend_read he y k]

lemma at_mon (w : Var n → ℤ) (s t : Var n) :
    atMono w (mon s t) = w s * w t := by
  unfold atMono
  rcases mon_cases s t with h|h <;> rw [h]
  exact mul_comm _ _

lemma renamed_eval (e : Fin l → Fin n) (X : Table n j) (s : Face j) (m : Mono l) :
    atMono (vertex (hom (rows X)) s) (renamed e m) =
    atMono (vertex (hom (rows (X ∘ e))) s) m := by
  have he (u : Var l) : vertex (hom (rows X)) s (u.map e) =
      vertex (hom (rows (X ∘ e))) s u := by
    cases u with
    | none => rw [Option.map_none,hom_none,hom_none]
    | some i => simp only [Option.map_some,hom_some,face_eq]; rfl
  rw [renamed,at_mon,he,he]
  rfl

lemma renamed_col (e : Fin l → Fin n) (X : Table n j) (m : Mono l) :
    (quadratics X).col (renamed e m) = (quadratics (X ∘ e)).col m := by
  rw [← column_extract,← column_extract]
  simp_rw [renamed_eval]

lemma extend_image (e : Fin l → Fin n) (X : Table n j) (x : Mono l → ℤ) :
    (quadratics X).mulVec (extendWord e x) = (quadratics (X ∘ e)).mulVec x := by
  change (quadratics X).mulVecLin (extendWord e x) = (quadratics (X ∘ e)).mulVecLin x
  have he : ∑ m, x m • unitAt m = x := by funext m; simp [unitAt,mul_ite]
  conv_rhs => rw [← he]
  simp only [extendWord,map_sum,map_zsmul,Matrix.mulVecLin_apply,mul_one_col,renamed_col]

end Cubes.Count
end FourTerm
