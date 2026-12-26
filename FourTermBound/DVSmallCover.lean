module

public import FourTermBound.DVSeparateRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

def visible (q : ℕ) (U : Fin m → Pt n) (y : Pt n) :=
  univ.filter fun i => ¬ (q:ℤ) ∣ pairing (U i) y

lemma visible_iff {U : Fin m → Pt n} {y : Pt n} {i : Fin m} :
    i ∈ visible q U y ↔ ¬ (q:ℤ) ∣ pairing (U i) y := by simp [visible]

def Covers (q l : ℕ) (U : Fin m → Pt n) (s : Finset (Pt n)) :=
  (∀ x ∈ s, (visible q U x).card < l) ∧
    ∀ x, (visible q U x).card < l → visible q U x ⊆ s.biUnion (visible q U)

lemma cover_exists (q l : ℕ) (U : Fin m → Pt n) :
    ∃ b, ∃ s, Covers q l U s ∧ s.card = b := by
  let S := univ.filter fun i => ∃ x, (visible q U x).card < l ∧ i ∈ visible q U x
  choose X hx using fun i : S => (mem_filter.mp i.property).2
  let T := univ.image X
  refine ⟨T.card,T,⟨?_,?_⟩,rfl⟩
  · intro x hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
    exact (hx i).1
  · intro x hx' i hi
    let j : S := ⟨i,mem_filter.mpr ⟨mem_univ _,x,hx',hi⟩⟩
    exact mem_biUnion.mpr ⟨X j,mem_image_of_mem _ (mem_univ _),(hx j).2⟩

theorem small_cover (hp : p.Prime) (e l : ℕ) (U : Fin m → Pt n) :
    ∃ s, Covers (p^e) l U s ∧ s.card ≤ n := by
  obtain ⟨s,hs,he⟩ := Nat.find_spec (cover_exists (p^e) l U)
  let V := visible (p^e) U
  have h (x : s) : ∃ i, i ∈ V x ∧ i ∉ (s.erase x.val).biUnion V := by
    by_contra! h'
    have ht : Covers (p^e) l U (s.erase x.val) := by
      refine ⟨fun z hz => hs.1 z (mem_of_mem_erase hz),?_⟩
      intro z hz i hi
      obtain ⟨y,hy,hw⟩ := mem_biUnion.mp (hs.2 z hz hi)
      by_cases hy' : y = x.val
      · subst y
        exact h' _ hw
      · exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hy',hy⟩,hw⟩
    have hn := Nat.find_min' (cover_exists (p^e) l U) ⟨_,ht,rfl⟩
    rw [← he] at hn
    exact (card_erase_lt_of_mem x.property).not_ge hn
  choose i hi using h
  refine ⟨s,hs,?_⟩
  rw [← Fintype.card_coe]
  apply separated_size hp (e:=e) (fun x => U (i x)) (fun x : s => x.val)
  intro x y
  rw [← Nat.cast_pow]
  constructor
  · intro hh hxy
    subst y
    exact (visible_iff.mp (hi x).1) hh
  · intro hxy
    by_contra hh
    exact (hi x).2 (mem_biUnion.mpr ⟨y.val,mem_erase.mpr
      ⟨fun h => hxy (Subtype.ext h.symm),y.property⟩,visible_iff.mpr hh⟩)

end CY
end FourTerm
