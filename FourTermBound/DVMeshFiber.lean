module

public import FourTermBound.DVMeshLarge

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

open DD.Binary
variable {G : Type} [Fintype G] {φ : Pt n → G}

def Classes (A : Table n) (φ : Pt n → G) :=
  ∀ p q, φ p = φ q → ∃ u : Pt n, vecMul u A = p-q

lemma fiber (hL : ∀ i, 0 < L i) (hs : 0 < s) (hc : Classes A φ) :
    ∃ S : Finset (Pt n), S.Nonempty ∧ Diameter (band A L s) S 2 ∧
      s^n*(∏ i, L i) ≤ S.card * (Fintype.card G:ℝ) := by
  have hn : (samples L s).Nonempty := card_pos.mp (by
    have hp : 0 < ((samples L s).card:ℝ) :=
      lt_of_lt_of_le (mul_pos (by positivity) (prod_pos fun i _ => hL i)) (many hL hs)
    exact_mod_cast hp)
  obtain ⟨U,hu,hp,he,hv⟩ := large_class φ hn
  obtain ⟨q,hq⟩ := hp
  have ht (p) : ∃ u : Pt n, p ∈ U → vecMul u A = p-q := by
    by_cases h : p ∈ U
    · obtain ⟨u,h'⟩ := hc p q (he p h q hq)
      exact ⟨u,fun _ => h'⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using ht
  refine ⟨U.image f,(show U.Nonempty from ⟨q,hq⟩).image f,?_,?_⟩
  · intro x hx y hy i
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [sub_vecMul,hf a ha,hf b hb,sub_sub_sub_cancel_right,asReal,Pi.sub_apply,Int.cast_sub,
      abs_le]
    have ha' := samples_at (hu ha) i
    have hb' := samples_at (hu hb) i
    constructor <;> linarith only [ha',hb']
  have hi : Set.InjOn f U := by
    intro x hx y hy he'
    have hq' := hf x hx
    rw [he',hf y hy] at hq'
    exact (sub_left_inj.mp hq').symm
  rw [card_image_iff.mpr hi]
  exact (many hL hs).trans (by exact_mod_cast hv)

end DG.Mesh
end FourTerm
