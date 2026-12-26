module

public import FourTermBound.DVDFObserveTree
public import FourTermBound.DVDFCanonical

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

variable {Ξ δ : Type} [DecidableEq δ] [Fintype β]
  {P : Link (Pt n) Ξ β (Pt n) δ} {g : Ξ → ℝ}

variable {I : Box} {W : Progressions I.n} {Q : Link (Pt I.n) Ξ β (Pt I.n) δ}
  {f e : Pt I.n → ℝ}

lemma control_caps (hv : Physical I b W) (h : Control I b c l f e) :
    admissible (uniform W.box.sites) (weight W f) ∧
    admissible (uniform W.box.sites) (weight W e) := by
  have hh (x) (hx : x ∈ W.box.sites) : W.point x ∈ I.sites :=
    hv.sub (by rw [← W.image_point]; exact mem_image_of_mem _ hx)
  exact ⟨fun x hx => by
    obtain ⟨h1,h2,h3⟩ := h.1 _ (hh x hx)
    exact ⟨h1,h2.trans h3⟩,fun x hx => by
    obtain ⟨h1,h2,h3⟩ := h.1 _ (hh x hx)
    exact ⟨h1.trans h2,h3⟩⟩

theorem Chart.compare (h : Chart Q L W (scalarCost b)) (hb : 100 ≤ b)
    (hv : Physical I b W) (hs : Control I b c l f e)
    (hg : admissible Q.n g) (hc : Link.Budget (scalarCost b) c l)
    (ht : t ⊆ Q.s) (hk : t.card ≤ allowance (scalarCost b)) (hf : Q.Free (scalarCost b) t) :
    Q.compare (weight W f) (weight W e) g c l ≤ exp (-(8*scalarCost b)) := by
  obtain ⟨ha,hd⟩ := control_caps hv hs
  apply h.initial.root ht
  intro w hw
  rw [h.law] at hw
  obtain ⟨p,hp⟩ := h.family.represent (n:=I.n) (t:=t) (w:=w) hw
  have hr := hs.2 W hv (ask L (scalarCost b) Q.s) (period L t) (h.family.period_pos _)
    (h.family.short hb hk) p
  exact h.tree hb hg hc ha hd hr rfl ht hf hp


end DF.Residues
end FourTerm
