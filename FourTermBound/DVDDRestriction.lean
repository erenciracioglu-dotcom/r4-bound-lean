module

public import FourTermBound.DVDDGraph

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

variable {U : Submodule ℝ (Twin m d)} {S : Line m d}

def Symmetric (F : Bi (Twin m d)) := ∀ x y, F x y = F y x

/-- The vanishing of (5) on the smaller span, after reversing the alternating form. -/
def Restricted (G : Law d 1) (F : Bi (Twin m d)) (U : Submodule ℝ (Twin m d)) :=
  ∀ y, vertical m y ∈ U → ∀ z ∈ U, F (vertical m y) z = G.cross y z.2 0

theorem Restricted.iso (hr : Restricted G F U) (hf : Symmetric F)
    (hx : vertical m x ∈ U) (hy : vertical m y ∈ U) : G.cross x y 0 = 0 := by
  have ha : F (vertical m x) (vertical m y) = G.cross x y 0 := hr x hx _ hy
  have hb : F (vertical m y) (vertical m x) = G.cross y x 0 := hr y hy _ hx
  rw [hf, hb,Signal.cross_reverse G y x,Pi.neg_apply] at ha
  linarith only [ha]

lemma graph_diff (t : Pt m) (S A : Line m d) :
    graph S t - graph A t = vertical m (S t-A t) :=
  Prod.ext (sub_self _) rfl

lemma Restricted.compare (hr : Restricted G F U) (hf : Symmetric F)
    (t : Pt m) (hs : graph S t ∈ U) (ha : graph A t ∈ U) :
    Bi.half F (graph S) t 0 = Bi.half F (graph A) t 0 + G.cross (S t-A t) (A t) 0 := by
  have hv := U.sub_mem hs ha
  rw [graph_diff] at hv
  have he : F (vertical m (S t-A t)) (graph A t) = G.cross (S t-A t) (A t) 0 :=
    hr _ hv _ ha
  have hz : F (vertical m (S t-A t)) (vertical m (S t-A t)) = 0 := by
    rw [hr _ hv _ hv]
    change G.cross (S t-A t) (S t-A t) 0 = 0
    rw [cross_self]
    rfl
  have hd := (sub_eq_iff_eq_add.mp (graph_diff t S A))
  simp only [Bi.half,hd,map_add,LinearMap.add_apply,hz,he]
  rw [hf (graph A t) (vertical m (S t-A t)),he]
  ring

lemma correction_high (G : Law d 1) (a s v : Vec d) :
    correction G (a-s) (a-(a-s)-v) v = G.cross a s + G.cross (s-v) v := by
  rw [correction,sub_sub_cancel,sub_add_cancel,cross_diff,cross_self,sub_zero]

def top (Z : Pt n → ℝ) (y : Pt n) : Vec 1 := fun _ => high Z y

lemma top_pure {Z : Pt n → ℝ} (h : Quadratic Z) : Pure (top Z) := by
  refine ⟨fun _ => ?_,funext fun _ => ?_,fun y => funext fun _ => ?_⟩
  · simpa only [top,sub_sub_cancel] using quad_diff h (high.remainder h).quadratic
  · simp only [top,high,neg_zero,Pi.zero_apply]
    ring
  simp only [top,high,neg_neg]
  ring

def error (G : Law d 1) (F : Bi (Twin m d)) (X S : Line m d) (Z : Pt m → ℝ) (t : Pt m) :=
  top Z t - G.cross (X t) (S t) - Bi.half F (graph S) t

lemma error_pure (G : Law d 1) (F : Bi (Twin m d)) (X S : Line m d)
    {Z : Pt m → ℝ} (h : Quadratic Z) : Pure (error G F X S Z) :=
  ((top_pure h).sub (Pure.cross G X S)).sub (Bi.pure_half F (graph S))

lemma Restricted.residual (hr : Restricted G F U) (hf : Symmetric F)
    (X : Line m d) (Z : Pt m → ℝ)
    (t : Pt m) (hs : graph S t ∈ U) (ha : graph A t ∈ U) :
    high Z t - correction G ((X-S) t) (X t-(X-S) t-A t) (A t) 0 =
    error G F X S Z t 0 + Bi.half F (graph A) t 0 := by
  simp only [AddMonoidHom.sub_apply,correction_high,error,top,Pi.sub_apply,Pi.add_apply,
    hr.compare hf t hs ha]
  ring

end DD
end FourTerm
