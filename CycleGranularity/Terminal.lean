module
public import CycleGranularity.NaturalCycle
public import CycleGranularity.Forced

@[expose] public section
open scoped BigOperators
namespace CycleGranular

def fixedEdges (n : ℕ) (w : ℕ→ℕ) : Selection :=
  (Finset.range n).filter (fun e => w e=3 ∨ w (next n e)=3)

def freeEdges (n : ℕ) (w : ℕ→ℕ) : Selection :=
  (Finset.range n).filter fun e =>
    e∉fixedEdges n w ∧
    w e≠0 ∧ w (next n e)≠0 ∧
    (w e≠1 ∨ prev n e ∉ fixedEdges n w) ∧
    (w (next n e)≠1 ∨ next n e ∉ fixedEdges n w)

lemma next_lt {n e : ℕ} (hn : 3≤n) : next n e<n :=
  Nat.mod_lt _ (by omega)

lemma next_prev {n i : ℕ} (hn : 3≤n) (hi : i<n) :
    next n (prev n i)=i := by
  unfold next prev
  by_cases hz : i=0
  · subst i
    simp [show n-1+1=n by omega]
  · simp [hz,show i-1+1=i by omega,Nat.mod_eq_of_lt hi]

lemma prev_next {n e : ℕ} (hn : 3≤n) (he : e<n) :
    prev n (next n e)=e := by
  unfold next prev
  by_cases H : e+1<n
  · simp [Nat.mod_eq_of_lt H,show e+1≠0 by omega]
  · have E : e+1=n := by omega
    simp [E]
    omega

lemma fixed_subset {n : ℕ} (hn : 3≤n) {w : ℕ→ℕ} {S : Selection}
    (hs : naturalCycle n w S) : fixedEdges n w ⊆ S := by
  intro e he
  simp only [fixedEdges,Finset.mem_filter,Finset.mem_range] at he
  rcases he with ⟨hlt,h|h⟩
  · have H := hs.2 e hlt
    rw [h,pair_three] at H
    exact H.2
  · have H := hs.2 (next n e) (next_lt hn)
    rw [h,pair_three,prev_next hn hlt] at H
    exact H.1

lemma fixed_at_three {n i : ℕ} (hn : 3≤n) (hi : i<n)
    {w : ℕ→ℕ} (hw : w i=3) :
    prev n i ∈ fixedEdges n w ∧ i ∈ fixedEdges n w := by
  simp [fixedEdges,hi,prev_lt hn hi,next_prev hn hi,hw]

lemma free_disjoint (n : ℕ) (w : ℕ→ℕ) {T : Selection} (hT : T⊆freeEdges n w) :
    Disjoint (fixedEdges n w) T := by
  rw [Finset.disjoint_left]
  intro e he ht
  exact (Finset.mem_filter.mp (hT ht)).2.1 he

lemma free_subset_range {n : ℕ} {w : ℕ→ℕ} : freeEdges n w ⊆ Finset.range n :=
  Finset.filter_subset _ _

lemma free_local {n i : ℕ} (hn : 3≤n) (hi : i<n) {w : ℕ→ℕ} {T : Selection}
    (hT : T⊆freeEdges n w) :
    (i∈T → i∉fixedEdges n w ∧ w i≠0 ∧
      (w i≠1 ∨ prev n i∉fixedEdges n w)) ∧
    (prev n i ∈ T → prev n i∉fixedEdges n w ∧ w i≠0 ∧
      (w i≠1 ∨ i∉fixedEdges n w)) := by
  constructor
  · intro H
    have A := (Finset.mem_filter.mp (hT H)).2
    exact ⟨A.1,A.2.1,A.2.2.2.1⟩
  · intro H
    have A := (Finset.mem_filter.mp (hT H)).2
    rw [next_prev hn hi] at A
    exact ⟨A.1,A.2.2.1,A.2.2.2.2⟩

theorem terminal_equiv {n : ℕ} (hn : 3≤n) (w : ℕ→ℕ)
    (hw : ∀ i<n, w i=0 ∨ w i=1 ∨ w i=3)
    (S₀ : Selection) (h₀ : naturalCycle n w S₀) (S : Selection) :
    naturalCycle n w S ↔
      forcedAllowed (fixedEdges n w)
        (fun T => naturalCycle n (fun _=>1) T ∧ T⊆freeEdges n w) S := by
  classical
  let F := fixedEdges n w
  let T := S\F
  have f₀ : F⊆S₀ := fixed_subset hn h₀
  constructor
  · intro hs
    have fS : F⊆S := fixed_subset hn hs
    have ht : T⊆freeEdges n w := by
      intro e he
      have esm : e∈S := Finset.mem_sdiff.mp he |>.1
      have enf : e∉F := Finset.mem_sdiff.mp he |>.2
      have er := Finset.mem_range.mp (hs.1 esm)
      have h1 := hs.2 e er
      have h2 := hs.2 (next n e) (next_lt hn)
      rw [prev_next hn er] at h2
      simp only [freeEdges,Finset.mem_filter,Finset.mem_range]
      refine ⟨er,enf,?_,?_,?_,?_⟩
      · intro z
        rw [z,pair_zero] at h1
        exact h1.2 esm
      · intro z
        rw [z,pair_zero] at h2
        exact h2.1 esm
      · by_cases z : w e=1
        · right
          intro H
          rw [z,pair_one] at h1
          exact h1 ⟨fS H,esm⟩
        · exact Or.inl z
      · by_cases z : w (next n e)=1
        · right
          intro H
          rw [z,pair_one] at h2
          exact h2 ⟨esm,fS H⟩
        · exact Or.inl z
    refine ⟨fS,⟨⟨ht.trans free_subset_range,?_⟩,ht⟩⟩
    intro i hi
    rw [pair_one]
    rintro ⟨hp,hr⟩
    have A := hs.2 i hi
    rcases hw i hi with z|z|z
    · rw [z,pair_zero] at A
      exact A.2 (Finset.mem_sdiff.mp hr).1
    · rw [z,pair_one] at A
      exact A ⟨(Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hr).1⟩
    · have H := (fixed_at_three hn hi z).2
      exact (Finset.mem_sdiff.mp hr).2 H
  · change F⊆S ∧ naturalCycle n (fun _=>1) T ∧ T⊆freeEdges n w → _
    rintro ⟨fS,hT,hTf⟩
    have hST (e : ℕ) : e∈S ↔ e∈F ∨ e∈T := by
      constructor
      · intro he
        by_cases H : e∈F
        · exact Or.inl H
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨he,H⟩)
      · rintro (H|H)
        · exact fS H
        · exact (Finset.mem_sdiff.mp H).1
    refine ⟨?_,?_⟩
    · intro e he
      rcases (hST e).mp he with H|H
      · exact Finset.mem_filter.mp H |>.1
      · exact free_subset_range (hTf H)
    · intro i hi
      obtain ⟨R,L⟩ := free_local hn hi hTf
      have base := h₀.2 i hi
      rcases hw i hi with z|z|z
      · rw [z,pair_zero] at base ⊢
        constructor
        · intro H; rcases (hST _).mp H with H|H
          · exact base.1 (f₀ H)
          · exact (L H).2.1 z
        · intro H; rcases (hST _).mp H with H|H
          · exact base.2 (f₀ H)
          · exact (R H).2.1 z
      · rw [z,pair_one] at base ⊢
        have mask := hT.2 i hi
        rw [pair_one] at mask
        rintro ⟨hp,hr⟩
        rcases (hST _).mp hp with hp|hp <;> rcases (hST _).mp hr with hr|hr
        · exact base ⟨f₀ hp,f₀ hr⟩
        · rcases (R hr).2.2 with H|H
          · exact H z
          · exact H hp
        · rcases (L hp).2.2 with H|H
          · exact H z
          · exact H hr
        · exact mask ⟨hp,hr⟩
      · rw [z,pair_three]
        exact ⟨fS (fixed_at_three hn hi z).1,fS (fixed_at_three hn hi z).2⟩


end CycleGranular
