module

public import FourTermBound.DVDGCube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G] {C : Pairing G} {f : G → ℂ}
  {α β : Type} {s q p : Finset α} {t : Finset β} {v : β → α → G}
  {δ μ θ L M N ε η ρ : ℝ}

def cuboid (s q p : Finset α) (u w a : α → G) (f : G → ℂ) (x : G) :=
  avg p fun i => avg p fun j =>
    rectangle s q u w (diff f (a i-a j)) (x+a j)

omit [Fintype G] in
lemma cuboid_nonneg (s q p : Finset α) (u w a : α → G) (f : G → ℂ) (x : G) :
    0 ≤ cuboid s q p u w a f x :=
  avg.nonneg fun _ _ => avg.nonneg fun _ _ => rect_pos _ _ _ _ _ _

lemma cuboid_mean (s q p : Finset α) (t : Finset β) (v : β → α → G)
    (a : α → G) (f : G → ℂ) :
    avg t (fun z => avg t fun w => avg univ (cuboid s q p (v z) (v w) a f)) =
      avg p (fun i => avg p fun j => pairMean s q t v (diff f (a i-a j))) := by
  have he (z w : β) :
      avg univ (cuboid s q p (v z) (v w) a f) =
      avg p (fun i => avg p fun j =>
        avg univ (rectangle s q (v z) (v w) (diff f (a i-a j)))) := by
    unfold cuboid
    rw [swap_three]
    exact avg.congr fun _ _ => avg.congr fun _ _ => avg_translate _ _
  simp only [he]
  have ht (z : β) :
      avg t (fun w => avg p fun i => avg p fun j =>
        avg univ (rectangle s q (v z) (v w) (diff f (a i-a j)))) =
      avg p (fun i => avg p fun j => avg t fun w =>
        avg univ (rectangle s q (v z) (v w) (diff f (a i-a j)))) := swap_three _ _ _
  simp only [ht]
  rw [swap_three]
  rfl

lemma cuboid_split (s q p : Finset α) (t : Finset β) (v : β → α → G) (f : G → ℂ) :
    avg t (fun y => avg t fun z => avg t fun w =>
      avg univ (cuboid s q p (v z) (v w) (v y) f)) =
    differences p t v (fun h => pairMean s q t v (diff f h)) := by
  simp only [cuboid_mean,differences]
  rw [swap_three]

theorem three_pairs (C : Pairing G) (hs : s.Nonempty) (hq : q.Nonempty) (ht : t.Nonempty)
    (ha : Spread s t v δ L) (hb : Spread q t v μ M) (hc : Spread p t v θ N)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hη : 0 ≤ η) (he : δ+ε*L ≤ η^2)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    avg t (fun y => avg t fun z => avg t fun w =>
      avg univ (cuboid s q p (v z) (v w) (v y) f)) ≤
    θ + N*(μ + M*η + C.cube f * (ε^4)⁻¹) := by
  rw [cuboid_split]
  apply (hc.nonnegative _ (fun _ => pairMean.pos _ _ _ _ _)
    (fun h => pairMean.cap hs hq ht v (diff_cap hf h))).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc.positive)
  apply (avg.mono (s:=univ) fun h _ =>
    pairMean.flat C hs hq ht ha hb hε hδ hμ hη he (diff_cap hf h)).trans
  rw [avg.add,avg.const univ_nonempty,avg.mul_right]
  exact le_rfl

end DG
end FourTerm
