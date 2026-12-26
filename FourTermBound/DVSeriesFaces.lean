module

public import FourTermBound.DVSeriesRead

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {ι : Type} [Fintype ι]

def flag (s t : Face j) : ℤ := if t = s then 1 else 0

def sign : Pos j → Face j → ℤ
  | .inl none => flag ∅
  | .inl (some i) => flag {i} - flag ∅
  | .inr p => flag {p.val.1,p.val.2} - flag {p.val.1} - flag {p.val.2} + flag ∅

lemma sign_bound (k : Pos j) (s : Face j) : |(sign k s:ℝ)| ≤ 4 := by
  have h (t : Face j) : |(flag t s:ℝ)| ≤ 1 := by unfold flag; split <;> simp
  rcases k with (_|i)|p
  · exact (h _).trans (by norm_num)
  · simp only [sign,Pi.sub_apply,Int.cast_sub]
    exact ((abs_sub _ _).trans (add_le_add (h _) (h _))).trans (by norm_num)
  simp only [sign,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (h _) (h _))) (h _))) (h _))).trans (by norm_num)

def extract (v : Face j → ℤ) (k : Pos j) := ∑ s, sign k s * v s

lemma extract_result (z : Pos j → ℤ) : extract (result z) = z := by
  funext k
  rcases k with (_|i)|⟨⟨i,v⟩,h⟩
  · simp [extract,sign,flag,ite_mul,result]
  · simp [extract,sign,flag,sub_mul,ite_mul,sum_sub_distrib,result]
  change i < v at h
  simp [extract,sign,flag,sub_mul,add_mul,ite_mul,sum_add_distrib,sum_sub_distrib,
    result,h.ne,h,h.not_gt]
  ring

lemma poly_extract (u : Batch j l) :
    extract (fun s => atFace u.1 s + ∑ i, atFace (u.2 i).1 s * atFace (u.2 i).2 s) = poly u := by
  have he := extract_result (poly u)
  rw [show result (poly u) = _ from funext (poly_read u)] at he
  exact he

end Series
end Cubes
end FourTerm
