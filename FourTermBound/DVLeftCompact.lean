module

public import FourTermBound.DVLeftMotion
public import FourTermBound.DVReadFactors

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

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Stretch
namespace Mark



lemma compact_join {P : Vec n → Prop} {Q : Vec m → Prop}
    (hP : IsCompact {x | P x}) (hQ : IsCompact {x | Q x}) :
    IsCompact {z | Stretch.join P Q z} := by
  have he : {z | Stretch.join P Q z} =
      (fun p : Vec n × Vec m => Fin.append p.1 p.2) '' ({x | P x} ×ˢ {x | Q x}) := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,y,hx,hy,rfl⟩
  rw [he]
  exact (hP.prod hQ).image (DS.joined_cont continuous_fst continuous_snd)

lemma compact_prod (V : Progressions n) : IsCompact {x | onProduct V x} :=
  (V.support.finite_toSet.image asReal).isCompact

lemma compact_left : IsCompact {x | legalLeft Z x} := by
  have hh {m : ℕ} (J : Band (B p) m) : IsCompact {x | x ∈ J.region} := isCompact_Icc
  exact compact_join (hh (source Z).paired)
    (compact_join (compact_join (hh (source Z).primary) (hh (source Z).extra))
      (compact_join (compact_prod (source Z).large) (compact_prod (source Z).smallPart)))

lemma in_domain (hz : z.inside (source Z)) : legalLeft Z (atLeft Z z) :=
  ⟨_,_,hz.2.2.2,⟨_,_,⟨_,_,hz.2.1,hz.2.2.1,rfl⟩,
    ⟨_,_,⟨_,hz.1.2.1,rfl⟩,⟨_,hz.1.1,rfl⟩,rfl⟩,rfl⟩,rfl⟩

lemma peak (F : Form (rest p A.a + outside Z.setup)) :
    ∃ z : Mark A, inside z (source Z) ∧
      ∀ x, legalLeft Z x → |F.eval x| ≤ |F.eval (atLeft Z z)| := by
  obtain ⟨y,hy⟩ := Z.V.present
  have he := in_domain Z _ (sample_inside (source Z) hy)
  obtain ⟨x,hx,hp⟩ := (compact_left Z).exists_isMaxOn ⟨_,he⟩
    (show Continuous (fun x => |F.eval x|) by unfold Form.eval;fun_prop).continuousOn
  obtain ⟨z,hz,rfl⟩ := left_witness Z hx
  exact ⟨z,hz,fun _ h => hp h⟩

end Mark

end Segment
end DN
end FourTerm
