module

public import FourTermBound.DVCubeSizes
public import FourTermBound.DVCubeDetect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}
variable {j : ℕ} {u : Option (Fin j) → κ → ℤ} {o : κ} {p : Fin j → κ}
open Matrix
variable {b r t : ℝ}

variable [DecidableEq κ]

structure Valid (o : κ) (u : Option (Fin j) → κ → ℤ) (b : ℝ) : Prop where
  root : u none o = 1
  steps : ∀ i, u (some i) o = 0
  independent : LinearIndependent ℝ (fun i : Fin j => fun t => (u (some i) t:ℝ))
  dim : (j:ℝ) ≤ b
  cost : ∀ i, Cost (u i) b

omit [Fintype κ] [DecidableEq κ] in
lemma Valid.vertex_root (h : Valid o u b) (s : Finset (Fin j)) : vertex u s o = 1 := by
  simp [vertex,Finset.sum_apply,h.root,h.steps]

lemma big_bound (hb : 100 ≤ b) : 6*b+2*b^2+1 ≤ b^9 := by
  linarith only [hb,power_step hb (by decide : 2 < 9),show 100*b ≤ b^2 by nlinarith only [hb]]

variable {η : Option (Fin j) → κ → ℤ}
omit [Fintype κ] in
lemma error_size (hb : 100 ≤ b) (h : Valid o u b) (p : Fin j → κ)
    (he : ∀ i, Cost (η i) (4*b+2*b^2)) (s : κ) :
    Cost (error u η (pivot u p).det s) (b^9) := by
  have hi (t : Fin j) : smallRow (pivot u p t) (exp b) := fun l => h.cost _ (p l)
  have hc : (Fintype.card (Option (Fin j)):ℝ) ≤ exp b := by
    rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    linarith only [h.dim,add_one_le_exp b]
  have ht := (Cost.unitAt s).scale (DK.det_cost (by linarith only [hb]) h.dim hi)
  have ha := Cost.sum (fun i => (he i).scale (h.cost i s)) hc
  exact ((ht.relax (by linarith only [hb])).sub ha).relax (by linarith only [big_bound hb])

theorem witness (hb : 100 ≤ b) (hc : (Fintype.card κ:ℝ) ≤ exp b)
    (h : Valid o u b) (hz : Fixed Z u) (he : pair R Z.val ≠ 0) :
    ∃ a c : κ → ℤ, Cost a (b^9) ∧ Cost c (b^9) ∧
      (∀ s, dotInt a (vertex u s) = 0 ∨ dotInt c (vertex u s) = 0) ∧
      ∃ z, W.mem z ∧ rowValue (contract R a c) z ≠ 0 := by
  obtain ⟨p,hp⟩ := exists_pivot h.independent
  have hd := forms_dual h.root h.steps hp
  have hx := forms_size hb h.dim hc h.cost o p
  rcases detect hz (forms o u p) hp he with ⟨s,t,hs⟩|⟨i,hi⟩
  · exact ⟨_,_,error_size hb h p hx s,(Cost.unitAt t).relax (by linarith only [big_bound hb,hb,sq_nonneg b]),fun v => Or.inl (hd.error_vertex s v),hs⟩
  exact ⟨_,_,(hx (some i)).relax (by linarith only [hb,big_bound hb]),
    ((hx (some i)).sub (hx none)).relax (by linarith only [hb,big_bound hb]),hd.bit i,hi⟩

end Cube
end DM
end FourTerm
