module

public import FourTermBound.DVDCGrid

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

abbrev Form (G : Type) [AddCommGroup G] := G × G →+ G
variable {A B C D : Form G}

def Free (A B : Form G) := Function.Injective (A.prod B)

omit [Fintype G] in
lemma Free.swap (h : Free A B) : Free B A := by
  intro x y he
  exact h (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

def Free.axes (h : Free A B) : G × G ≃+ G × G :=
  AddEquiv.ofBijective (A.prod B) (Finite.injective_iff_bijective.mp h)

lemma Free.axes_left (h : Free A B) (x : G × G) : A (h.axes.symm x) = x.1 :=
  congrArg Prod.fst (h.axes.apply_symm_apply x)
lemma Free.axes_right (h : Free A B) (x : G × G) : B (h.axes.symm x) = x.2 :=
  congrArg Prod.snd (h.axes.apply_symm_apply x)

lemma Free.separated (h : Free A B) (ha : Free A C) (hb : Free B C) :
    Separated (C.comp h.axes.symm.toAddMonoidHom) := by
  constructor
  · intro x y he
    have hh : B (h.axes.symm (x,0)) = B (h.axes.symm (y,0)) := by rw [h.axes_right,h.axes_right]
    exact congrArg Prod.fst (h.axes.symm.injective (hb (Prod.ext hh he)))
  intro x y he
  have hh : A (h.axes.symm (0,x)) = A (h.axes.symm (0,y)) := by rw [h.axes_left,h.axes_left]
  exact congrArg Prod.snd (h.axes.symm.injective (ha (Prod.ext hh he)))

structure Quad (A B C D : Form G) : Prop where
  ab : Free A B
  ac : Free A C
  ad : Free A D
  bc : Free B C
  bd : Free B D
  cd : Free C D

lemma Quad.rebase (h : Quad A B C D) : Frame (h.ab.axes.symm.trans h.cd.axes) :=
  ⟨h.ab.separated h.ac h.bc,h.ab.separated h.ad h.bd⟩

omit [Fintype G] in
lemma Quad.third (h : Quad A B C D) : Quad A D B C :=
  ⟨h.ad,h.ab,h.ac,h.bd.swap,h.cd.swap,h.bc⟩

omit [Fintype G] in
lemma Quad.fourth (h : Quad A B C D) : Quad A C B D :=
  ⟨h.ac,h.ab,h.ad,h.bc.swap,h.cd,h.bd⟩

lemma Free.average (h : Free A B) (f : G → G → ℝ) :
    av (fun x => f (A x) (B x)) = av (fun a => av (f a)) :=
  (av_map h.axes.bijective (fun x => f x.1 x.2)).trans (av_pair _)

lemma Free.mean (h : Free A B) (a b : G → ℝ) :
    av (fun x => a (A x) * b (B x)) = av a * av b := by
  rw [h.average (fun x y => a x*b y)]
  simp only [av_mul,av_right]

lemma Free.first (h : Free A B) (a : G → ℝ) : av (fun x => a (A x)) = av a := by
  simpa only [av_const] using h.average (fun x _ => a x)

end DC
end FourTerm
