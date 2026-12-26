module

public import FourTermBound.DVCoordinates

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {P : Pivots a k} {α : Type} {r w : ℝ}

lemma thin {ι : Type} (J : Finset ι) {S : Finset α} (hs : S.Nonempty)
    (good : ι → Finset α → Prop)
    (keep : ∀ i, ∀ U V, U ⊆ V → good i V → good i U)
    (find : ∀ i, ∀ V ⊆ S, V.Nonempty →
      ∃ W ⊆ V, W.Nonempty ∧ (V.card:ℝ) ≤ exp r*W.card ∧ good i W) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (J.card*r)*W.card ∧ ∀ i ∈ J, good i W := by
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Subset.rfl,hs,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨V,hv,hne,hc,hg⟩ := ih
    obtain ⟨W,hw,hw',hc',hg'⟩ := find i V hv hne
    refine ⟨W,hw.trans hv,hw',?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]
      exact hc.trans (mul_le_mul_of_nonneg_left hc' (exp_pos _).le)
    · intro j hj
      rcases mem_insert.mp hj with e|hj
      · exact e.symm ▸ hg'
      · exact keep j W V hw (hg _ hj)

def Tracks (R : Blocks n a l) (U : Progressions n) (F : Test d k) (g : Orbit n d k)
    (P : Pivots a k) (r : ℝ) (v : Fin k → Vec n) (D : Pt n) (p : Pt d) :=
  ∀ j, load U.box (v j - Pack.slope (phase R U g F (P.row j) (P.ν j) D p)) ≤ exp (10*r)

lemma Spans.pack {S : Finset α} {D : α → Pt n} {p : α → Pt d}
    (hp : Spans R U F g b r P) (h : Input C b R U F N) (hr : b^10 ≤ r) (hw : r ≤ w)
    (hs : S.Nonempty) (hD : ∀ i ∈ S, Fits U.box (D i))
    (hρ : ∀ i ∈ S, Bounded (rem (U.reindex g) (D i) (p i)) (tiny w)) :
    ∃ W ⊆ S, W.Nonempty ∧ (S.card:ℝ) ≤ exp (k*(10*r))*W.card ∧
      ∃ v : Fin k → Vec n, ∀ x ∈ W, Tracks R U F g P r v (D x) (p x) := by
  let good (j : Fin k) (W : Finset α) :=
    ∃ v : Vec n, ∀ x ∈ W,
      load U.box (v-Pack.slope (phase R U g F (P.row j) (P.ν j) (D x) (p x))) ≤ exp (10*r)
  have keep : ∀ j V W, V ⊆ W → good j W → good j V := by
    rintro j V W hv ⟨v,hv'⟩
    exact ⟨v,fun x hx => hv' x (hv hx)⟩
  have find (j : Fin k) (V : Finset α) (hv : V ⊆ S) (hne : V.Nonempty) :
      ∃ W ⊆ V, W.Nonempty ∧ (V.card:ℝ) ≤ exp (10*r)*W.card ∧ good j W := by
    exact (hp.rows j).pack (D:=D) (p:=p) h hr hw hne (fun x hx => hD x (hv hx))
      (fun x hx => hρ x (hv hx))
  obtain ⟨W,hW,hne,hc,hg⟩ := thin univ hs good keep find
  rw [card_univ,Fintype.card_fin] at hc
  choose v hv using fun j => hg j (mem_univ j)
  exact ⟨W,hW,hne,hc,v,fun x hx j => hv j x hx⟩

lemma size12 (hb : 100 ≤ b) : b^10 ≤ b^12 :=
  pow_le_pow_right₀ (by linarith only [hb]) (by decide)

lemma Tracks.close {s : Pt n} {p : Pt d} {v : Fin k → Vec n}
    (h : Tracks R U F g P r v s p) (j : Fin k) (i : Fin n) :
    U.len i * |residual (v j i-Pack.slope (phase R U g F (P.row j) (P.ν j) s p) i)| ≤
      exp (10*r) :=
  (Pack.dist (U.len i) (v j i-Pack.slope (phase R U g F (P.row j) (P.ν j) s p) i)).trans
    ((amp_coord U.box (v j-Pack.slope (phase R U g F (P.row j) (P.ν j) s p)) i).trans (h j))

end DJ
end FourTerm
