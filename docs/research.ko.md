# AI 보조 증명에서 실제로 확인할 수 있는 것

2027년 1월 2일 · [프로젝트](../README.md) · [검증 기록](../verification/README.md)

이 노트는 이항 골드바흐에 관한 최근 연구와 AI를 이용한 증명 공개 사례를 읽고, 각 성과의 가정과 결론을 비교한다. 외부 프로젝트에 대해서는 아래의 논문 판본, 코드와 저자 또는 제삼자의 검증 기록을 확인했다. 외부 프로젝트 전체를 여기서 재빌드하지 않았다. 이 저장소에서 직접 실행한 검사는 [별도 기록](../verification/audit.json)에 있다.

## 1. 무엇이 남아 있는가

강한 골드바흐 추측은 **모든** 짝수 $N\ge4$에 대해 $N=p+q$인 두 소수가 존재한다는 명제다. $p=q$도 허용한다. 이 프로젝트가 주로 다루는 서로소 조건은 같은 소수를 두 번 쓰는 경우를 제외한다. 따라서 그 조건 아래에서 표시를 찾는 것은 충분조건이다. 작은 수에 대해서는 차이가 실제로 생긴다. 예를 들어 $4=2+2$다.

$N=2m$으로 쓰면 $p$가 소수일 때 반사된 수 $2m-p$도 소수인지가 관건이다. 반사 자체는 두 번 적용하면 원래 수로 돌아온다는 것만 보장한다. 소수 집합을 보존하지는 않는다. 예를 들어 $N=20$에서 $7$은 $13$으로, $11$은 $9$로 간다.

### 전칭, 예외 수, 소인수 수

| 공개 결과 | 읽은 진술 | 전칭 이항 문제에 남긴 과제 |
|---|---|---|
| [GaP의 누적 예외 집합](https://github.com/GaP-Official/goldbach-exceptional-set/blob/3391de868c4fb7a486ed7734114ab8930b78bb9b/lean/GoldbachCumulative.lean#L122-L137) | `simultaneous`는 어떤 $0<\delta<1/9$와 문턱 $T$에 대해 $X\ge T$이면 두 예외 개수가 모두 $X^{1/9-\delta}$ 이하라고 한다. 그중 하나는 $X$ 이하의 누적 개수다. | 우변이 증가하므로 예외가 무한히 남는 경우와도 양립한다. [프로젝트 설명](https://github.com/GaP-Official/goldbach-exceptional-set/tree/3391de868c4fb7a486ed7734114ab8930b78bb9b)에도 유효한 수치 문턱을 주지 않는다고 명시한다. |
| [Our Goldbach, 논문 v2 정리 2](https://arxiv.org/html/2612.38135v2) | $N=p+m$이고 $\Omega(m)\le2$다. 여기서 소인수는 중복도까지 센다. [해당 판본의 Lean 정리](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/06bdfdae55bee0f9b53cc09224c3252ebf08eb0e/lean/Migrated/Visio-Vanitas/buchstab-switching/k2/BuchstabSwitchingK2/AllEvenOnePlusTwo.lean#L22-L37)에는 디리클레 $L$ 함수의 영점 조건과 작은 짝수에 대한 전제가 들어간다. | $m=15$ 같은 수를 허용한다. 같은 논문 정리 3의 두 기약다항식 결과는 $\mathbb F_2[t]$ 위에서 성립한다. |
| [중앙 제5근 체의 네 조건](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3ce03507647e459ff8633ba8894f8f26c2fc2321/lean/Conjectures/Goldbach/RoughFifthJointExceptions.lean#L542-L558) | 중앙의 소수 $p$에 대해 $N-p$의 최소 소인수가 $N^{1/5}$보다 큰 후보를 다룬다. 네 조건이 동시에 맞지 않는 짝수의 수는 각 $\theta>1/3$에 대해 $O_\theta(X^\theta)$다. | 네 조건 중 하나가 이미 소수쌍의 수에 대한 하한이다. 예외가 허용되는 위치를 봐야 한다. |
| [Oliveira e Silva, Herzog, Pardi의 계산](https://sweet.ua.pt/tos/bib/4.12.html)과 [Helfgott의 삼항 정리](https://arxiv.org/abs/1312.7748) | 전자는 $4\cdot10^{18}$까지 이항 명제를 확인했다. 후자는 5보다 큰 홀수를 세 소수의 합으로 표시한다. | 유한 계산과 삼항 정리는 각각 범위와 항의 수가 다르다. |

예를 들어 $N_j=2^{3^j}$ 꼴의 수는 $X$ 이하에 $O(\log\log X)$개밖에 없다. 이들이 모두 예외라 가정해도 위와 같은 양의 지수를 갖는 예외 수 추정과 모순되지 않는다. **실제 소수에서 이 수들이 예외라는 뜻은 없다.** [누락 모형 원고](../papers/missing-sums.pdf)는 같은 수열이 빠지도록 합성수 집합을 직접 구성해 어떤 분포 검사가 이 현상을 감지하는지 따진다.

## 2. 직접 비교한 선행 연구

### 부호를 쓰는 합성수 상관합

[Goldbach Research Desk의 Dual 및 Power](https://gist.github.com/eugenewang5425/054795ec28c20d15c4957c70df4631c1), [Transfer](https://gist.github.com/eugenewang5425/507e3c064d3d6f2f548061b80e430d23), [Growing](https://gist.github.com/eugenewang5425/cf0741f5bf557f5db2692f44aef13868)과 [Wakid의 Hexagon 원고 정리 1.1, 1.3](https://hexagonmath.org/pdf/2612.07344v1)은 직접 비교할 공개 자료다. 합성수에 부호를 주어 소수쌍의 상관합을 옮기는 아이디어와 반사된 소수에 대한 검사는 이 문헌에 이미 등장한다. Growing의 식 (22)–(25)에는 임의의 고정 로그 거듭제곱만큼 오차를 줄이는 비교도 있다. 공개 연구 노트와 전자원고로 취급했다.

[합성수 색 원고](../papers/composite-colors.pdf)에서 검토할 부분은 서로 겹치지 않는 집합, 로그를 제거한 뒤의 계수 $0,\pm1$, 합을 정한 뒤에도 성립하는 구간 추정, 모든 오차 차수에 공통으로 쓰는 한 번의 선택이 **동시에** 가능한가다. 기존 가중치 하나로 이 조건들이 자동으로 충족되지는 않는다. 원고 마지막 절은 크기가 비슷한 서로 다른 소수 여섯 개의 곱에서 기존 가중치를 $\log n$으로 나눈 값이 2에 접근하는 계산과, 서로 떨어진 두 구간의 반소수로 항의 수가 커지는 현상을 제시한다. 어느 쪽도 기존 연구의 오류를 뜻하지 않는다.

### 분포 검사에서 빠지는 정보

[Ford와 Maynard의 소수 생성 체 이론](https://arxiv.org/abs/2407.14368)은 주어진 체 정보로 소수를 얼마나 포착할 수 있는지를 다룬다. [Banks, Ford, Tao의 모형](https://arxiv.org/abs/1908.08613)은 확률적 선택으로 소수의 국소 패턴을 연구한다. [Sai의 2026년 원고](https://www.preprints.org/manuscript/202612.0162)는 유한 범위의 실제 소수에 무작위 가중치를 주어 지정한 쌍을 배제하는 한편 진행합과 푸리에 계수를 제어한다. 특정 목표를 빼는 선택법에 선행 연구가 있다.

[누락 모형 정리 1](../papers/missing-sums.pdf)은 제곱인수가 없는 홀수 합성수들로 서로 겹치지 않는 여러 집합을 구성한다. 그중 $\mathcal P+\mathcal P$에서 무한히 많은 짝수가 빠진다. 산술진행 분포는 $\mathcal P$의 로그 가중치 $P$에도 적용된다. 반사 검사에서 $F(N-au)$ 쪽은 $D_i,D,T$에 한정된다. 실제 소수의 가중치와 $P$는 반대편 입력 $f_a(u)$의 선택지다. 정리 2는 부호 조건을 추가한 변형의 검사 범위를 명시한다. 이 모형의 수에는 특정 크기 범위의 소인수가 있다. 소인수를 직접 검사하면 소수와 구별할 수 있다. 따라서 **명시한 검사의 한계**에 대한 결과다.

두 비음수 가중치를 쓰는 [세 항 하한](../papers/paired-cost.pdf)은 또 다른 접근이다. 소수를 위에서 덮는 두 함수 $S,T$에 대해 진짜 소수의 로그 가중치를 $\theta$라 쓰자. $\mathcal C$가 고정한 짝수에서의 음이 아닌 가중 상관합이면

$$
\mathcal C(\theta,\theta)\ge
\mathcal C(S,\theta)+\mathcal C(\theta,T)-\mathcal C(S,T).
$$

Lean의 [세 항 정리](../Goldbach/Threshold.lean)는 충분조건을 보인다. 우변을 양수로 만들 수 있는지가 별도의 수학 문제다. [유계 가중치 분석](../papers/paired-cost.pdf)은 특정한 길이의 두 약수합을 쓸 때 우변이 얼마만큼 음수가 되는지 다룬다. [비음수 극값 원고](../papers/extremal-pairs.pdf)는 점별 상한을 풀고 정규화한 최댓값을 연구한다. 이 원고들은 [Bombieri–Vinogradov 정리와 쌍선형 버전](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/) 등 지필 입력을 사용한다.

### 반사된 두 수의 약수를 함께 검사할 때

[Wakid의 10절 식 (64)](https://hexagonmath.org/pdf/2612.07344v1#page=26)는 두 약수의 곱에 상한을 두고, 계수의 크기와 변동량을 제한하며, 미리 정한 상대 함수에 대한 근사 보존을 거의 모든 목표에서 연구한다. [Wroński의 2절](https://hexagonmath.org/pdf/2612.13167v1#page=4)은 예외 집합 크기를 추정하면서 두 수의 인수 유형을 결합한다. 이 두 전자원고와 방법의 유사점이 있다. 어느 쪽도 이번 정리의 전제로 사용하지 않았다.

[공동 약수합 원고](../papers/joint-divisors.pdf)에서 다룬 질문은 다음과 같다. 짝수 하나를 고정한 뒤 두 약수의 조합마다 실수 계수를 자유롭게 쓰고, 실제로 나타난 합성수쌍에서만 비음수를 요구하면, 소수쌍의 하한은 얼마나 커질까. 유한한 경우의 쌍대 문제에서는 합성수쌍에 붙인 가중치의 총합을 줄이면서 각 약수 조합에 해당하는 가중합을 **정확히** 유지한다. 상수항은 제외한다. 두 약수에 별도의 작은 상한을 두므로 식 (64)의 전체 범위를 포함하지 않는다.

[1978의 검산](../experiments/joint/README.md)은 계수표 하나로 구간 전체를 검사한다. 구간을 나눌 수 있으면 서로 다른 최적화 문제가 된다. 큰 짝수에서는 계수표의 개수와 약수 범위를 연동했다. 정리 1에서 $a=b=1/26$이면 $N^{3/4}$개까지 구간을 나누어도 전체 최적 점수의 주항은 곱 하나를 사용했을 때와 같다. [짧은 산술진행에서의 소수 추정](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=2)을 비롯한 해석적 입력과 완성 가능한 합성수쌍의 개수 하한은 지필 증명에 남아 있다.

### 왜 불 대수의 차수가 등장하는가

서로 다른 소수 $p_1,\ldots,p_n$의 부분집합을 택하고 그 곱에서 약수합을 계산하자. $p_i$가 포함됐는지를 나타내는 비트를 $x_i$라 하면 제곱인수 없는 약수의 지시함수는 해당 비트들의 곱이다. 길이가 $X^\alpha$이고 $t>0$에 대해 모든 $p_i>X^t$이면 다항식의 차수는 $\lfloor\alpha/t\rfloor$ 이하다. 약수합이 취하는 값의 종류가 적으면 이 다항식에도 제약이 생긴다.

* [Cohen, Shpilka, Tal의 고정된 값 집합 결과](https://eccc.weizmann.ac.il/report/2011/002/download#page=3)와 [Filmus의 슬라이스 정리](https://arxiv.org/abs/2203.04760)가 배경이다. [우리 격자 원고](../papers/few-values.pdf)는 값 집합의 위치도 매번 달라질 때의 균일한 차수 하한을 다룬다. Lean의 [고정 집합 정리](../Goldbach/GridRigidity.lean)는 이보다 범위가 좁다.

* [Sun과 Wang의 2026년 원고](https://arxiv.org/html/2611.26446v1)는 비상수 대칭 불 함수에 대해 $n-O(n^{1/3}(\log n)^{2/3})$라는 차수 하한을 제시한다. 저자들은 Claude Code와 Codex의 역할을 밝히고 번호가 붙은 결과를 Lean으로 검증했다고 보고한다. 두 값에서 이 강한 차수 추정이 이미 있다. 여기서 관심을 둔 대상은 임의의 실수 값 집합과 그 위치의 변화다.
* [최적화 문제 37a의 기록](https://teorth.github.io/optimizationproblems/constants/37a.html)은 차수와 민감도의 지수 $\sigma$와 특정 차수에 대한 유한 결과를 구분한다. [계수 복원 원고](../papers/exact-covers.pdf)는 이 지수를 반소수의 최소 비용 상수에 연결한다. $\sigma$의 값을 확정하지 않는다. [경계 원고](../papers/critical-range.pdf)에는 값의 개수와 길이 지수의 곱이 1에 이르렀을 때의 다른 현상을 적었다.

### 빈 열에서 제타함수의 영점으로

[Redheffer 행렬에 관한 Vaughan의 연구](https://personal.science.psu.edu/rcv4/personal/Publications/REDCONF.pdf)는 나눗셈 관계를 담은 정사각행렬의 행렬식과 메르텐스 함수를 연결한다. [Lagarias의 판정법](https://arxiv.org/abs/math/0008177)은 약수의 합과 조화수를 쓴다. [이번 원고](../papers/critical-columns.pdf)의 행과 열은 홀수이면서 제곱인수가 없는 정수다. 실험값은 한 구간에서 허용된 배수가 하나도 없는 열의 개수 또는 그 하한이다. 선행 연구의 판정법과 최종 명제가 다루는 통계량을 구분해야 한다.

**열 개수에서 한쪽 오차로 가는 방향**은 다음 단계로 확인한다. $Q(u)=\psi(Cu)-\psi(u)$로 두면 모든 $X>0$에 대해 균일하게 $\log(1+N)$의 주항은 $\log X-\inf_{u\ge Y}Q(u)-\sqrt Y$의 양의 부분이고 오차는 $o(\sqrt Y)$이다. 시작점을 바꿀 수 있어 $\inf_{u\ge Y}Q(u)$를 $Q(Y)$로 곧바로 교체할 수 없다. [비용 상한과 하한](../Goldbach/CriticalCount.lean), [희소 표본](../Goldbach/SquareSampling.lean), [자연수의 거듭제곱과 나눗셈](../Goldbach/IntegerWindow.lean), [한쪽 오차 누적](../Goldbach/ChebyshevLower.lean)을 다시 계산할 수 있다. 이 부분은 Mathlib의 소수정리를 쓰며 짧은 구간 추정은 전제하지 않는다. $X$에 대한 제한을 없애기 위해 [최솟값에 가까운 후보를 좁히고](../Goldbach/NearMinimum.lean), [먼 구간을 한꺼번에 세는 단사](../Goldbach/OddCofactor.lean)를 썼다. 고정된 $C>1$과 허용 오차마다 $Y$의 문턱 하나가 모든 $X>0$에 적용된다.

**한쪽 오차에서 리만 가설로 가는 마지막 단계**는 고전적인 양의 적분 논증이다. [Daniel Toupin의 Mathlib 제안 46028](https://github.com/leanprover-community/mathlib4/pull/46028)은 작성자가 AI로 코드를 생성하고 직접 검토했다고 밝힌 조건부 정리다. 이 제안은 2026년 12월 10일에 병합되지 않은 채 닫혔다. [AIOvernight의 von Koch 형식화](https://github.com/AIOvernight/rh-prime-error)는 [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)를 바탕으로 반대 방향의 결과도 보고한다. 이들 코드를 이번 저장소에 가져오거나 여기서 다시 검증하지 않았다. 우리 구현은 실수 방향 평행이동의 차로 테일러 계수의 부호를 얻고, 가장 가까운 영점과 그 왼쪽 실수축의 유수들을 [원판 안에서 비교한다](../Goldbach/LandauDisc.lean). 한쪽 오차 판정법 자체에 최초성을 주장하지 않는다.

**리만 가설에서 빈 열의 성장률로 가는 증명**에는 [정칙화한 제타함수의 로그미분 추정](../Goldbach/ZeroStrip.lean)을 사용했다. $\psi$는 소수 거듭제곱에서 불연속이므로 $\mathcal P(x)=\int_{(1,x]}(\psi(u)-u+1)\,du/u$에 [멜린 역변환](../Goldbach/PsiInversion.lean)을 적용한다. 양쪽 길이 1인 구간에서 단조성을 이용하면 $1/2<b<1$인 고정된 각 $b$에 대해 $\lvert\psi(x)-x\rvert\le K_b x^b$가 [모든 $x\ge3$에서 성립한다](../Goldbach/PsiRecovery.lean). 이로써 두 성장 판정식의 [역방향도 검증했다](../Goldbach/VonKochBridges.lean). 이 증명에는 Mathlib 이외의 수학 라이브러리가 필요 없다. 더 정밀한 $\sqrt{x}\log^2 x$ 경계는 이 형식화의 범위 밖이다.

**빈 열이 하나라도 있는지에 대한 검사**로 바꾸려면 모든 $X>0$에서 같은 오차를 써야 한다. $m=n^2$, $\nu=\inf_{u\ge m}(\psi(2u)-\psi(u))$라 두자. [양쪽 경계](../Goldbach/ColumnSwitch.lean)는 충분히 큰 각 $n$에서 $\log X<\nu$이면 빈 열이 없고, 빈 열이 없다면 $\log X\le\nu+2n$이 된다고 한다. 이로써 개수를 세지 않고도 리만 가설과 동치인 [두 가지 정수 조건](../Goldbach/BinaryStatements.lean)을 얻는다.

진법의 밑 $g\ge2$를 먼저 정한다. 이때 $n$의 자릿수를 $\ell$이라 하고 $h=n\ell^5$로 둔다. 리만 가설이 성립하면 $n(\log n)^4$ 정도의 오차를 $h$로 흡수할 수 있다. 앞에서 고정했던 적분 경로의 실수부를 $1/2+1/\log x$로 바꿔 [$\psi(x)$의 네제곱 로그 오차](../Goldbach/LogarithmicLoss.lean)를 얻었고, 이 결과로 [$\nu$의 오차](../Goldbach/EnvelopeLoss.lean)를 제어했다. 역방향에서는 $h$가 모든 고정 $b>1/2$에 대해 $o(n^{2b})$이면 충분하다.

[이진법의 유한 구간](../Goldbach/FiniteBinary.lean)에서는 정수 $n$의 자릿수에 따라 경우를 나눴다. [소수 곱의 하계](../Goldbach/DyadicTheta.lean)는 $\vartheta(2k)-\vartheta(k)>11k/20$을 $k\ge2^{40}$에서 보장한다. 한쪽 범위에서는 이 부등식이 빈 열의 존재를 배제한다. 다른 쪽에서는 [곱에 붙일 정수](../Goldbach/BarrierAtSquare.lean)를 체로 골라 빈 열을 만든다. 작은 지수에는 [다른 체](../Goldbach/BarrierAtSmall.lean)를 쓴다. 따라서 $2\le n\le21{,}701{,}388$은 지수의 범위이고 오른쪽의 $X$에는 상한이 없다. $n\le6{,}436{,}343$인 이 구간의 처음 부분에서는 왼쪽에 검사할 열이 없다.

**진동과 분포의 지필 증명**은 [Guth–Maynard, 따름정리 1.3](https://arxiv.org/pdf/2405.20552#page=2)으로 하한을 취하는 구간을 줄인다. 이어 [명시공식](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=200)과 [영점 개수](https://arxiv.org/abs/2107.06506)를 사용한다. [Akbary–Ng–Shahabi](https://arxiv.org/abs/1306.1657)가 연구한 소수 오차의 극한분포와 비교할 때, 여기서는 하한을 취하고 양의 부분을 남긴 뒤 드문 표본까지 옮기는 세 과정이 추가된다. 특히 거의 모든 점에서만 성립하는 공식을 수열에 대입할 수 없다. 원고 6.2절에서는 인접한 작은 구간의 평균으로 이 문제를 처리한다.

## 3. AI 보조 연구의 공개와 검증

서로 다른 작업에 대해 연구자가 무엇을 고정했는지, AI가 어느 단계에 쓰였는지, 외부 독자가 무엇을 다시 실행할 수 있는지 살폈다.

**문제를 먼저 확정한다.** [AlphaProof Nexus 연구진](https://arxiv.org/abs/2605.22763v2)은 조사한 353개 Erdős 문제 가운데 9개를 해결했다고 보고했다. [125번 토론](https://www.erdosproblems.com/forum/thread/125)과 [하밀도 판의 Lean 파일](https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/ErdosProblems/erdos_125.variants.positive_lower_density.lean)은 밀도의 종류에 따라 명제가 바뀌는 사례다. 이 비율을 골드바흐 추측의 성공 확률로 환산할 근거는 없다. 여기서는 “고정된 모든 짝수”, “평균”, “예외 개수”, “충분조건”을 따로 표시했다.

**진술을 구현과 분리한다.** [Sutherland의 페르마 마지막 정리 검증 자료](https://math.mit.edu/~drew/flt/)는 여러 자연스러운 정리문과 원래 코드에서 증명된 정리 사이의 관계를 별도의 파일로 확인한다. [AI 보조 푸앵카레 추측 형식화](https://arxiv.org/abs/2610.08329) 역시 수학적 진술과 검증 자료를 같이 제공한다. 우리는 [Statements.lean](../Goldbach/Statements.lean)에 Mathlib만 가져오는 일곱 명제를 적었다. 다섯 명제는 별도 해석적 입력 없이 증명했다. 나머지 두 명제는 아래에서 설명하는 짧은 구간 추정을 전제로 한다. [Bridges.lean](../Goldbach/Bridges.lean)은 정수로 자른 길이와 실수 경계, 소인수 조건과 구간 끝점의 대응을 증명한다. 두 파일 모두 같은 프로젝트에서 작성했으므로 외부 연구자가 독립적으로 문제를 정해 준 경우와는 검증의 독립성이 다르다.

**검증 도구별로 무엇을 검사했는지 남긴다.** [Sutherland의 또 다른 검증 기록](https://math.mit.edu/~drew/grh/)은 모듈의 재빌드, 공리 목록, 커널 재검사, 독립 명제와의 대조를 별도로 보고한다. [Lean 4.36의 외부 커널 안내](https://lean-lang.org/doc/reference/4.36.0/External-Kernels/)도 구현들 사이의 관계를 명시한다. 이 프로젝트는 소스를 새 임시 폴더로 컴파일하고, 이름을 붙인 선언마다 공리를 감사한 뒤 커널 재검사와 내보낸 증명의 재검사를 수행한다. 같은 구현을 다시 실행하거나 같은 계보의 검사기를 함께 실행한 것을 독립적인 제삼자 검토로 세지 않는다.

**지필 문헌을 어디에서 쓰는지 명시한다.** [Jia의 정리](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1)는 충분히 작은 고정값 $\eta>0$과 충분히 큰 $B$에 대해, $(N,2N)$ 안의 정수 $n$ 중 $(n,n+n^{1/20+\eta})$에서 충분한 수의 소수를 찾지 못하는 예외가 $O(N/(\log N)^B)$개임을 준다. 여기에 양 끝점을 포함하고 소수를 하나만 요구하면 [정리문 파일](../Goldbach/Statements.lean)의 `shortIntervalInput`을 얻는다. 이 가정은 어떤 작은 폭 $\delta>0$을 주어도 그 안에서 지수 $\theta\in(1/20,1/20+\delta)$를 하나 택할 수 있으면 충분하고 로그 분모의 지수도 2만 요구한다. [복원 원고 5절](../papers/prime-gaps-rank.pdf)은 이 입력에서 [전체 복원](../Goldbach/LogRecovery.lean)과 [예외 열 상한](../Goldbach/GapTail.lean)이 어떻게 따라오는지, 소수정리만 써도 어떤 결과가 남는지 설명한다. Jia의 정리 자체를 이 저장소에서 Lean으로 증명한 것은 아니다.

**중간 추정의 가정을 확인한다.** [해석 상수 개선 연구](https://arxiv.org/abs/2611.10961)는 AI가 증명의 중간 부등식을 바꾸는 과정과 부분 형식화의 활용 사례다. [저자들의 저장소](https://github.com/alan2326/proof-refinement)에서는 외부 계산도 확인할 수 있다. 이 프로젝트에서는 계수의 평균에 필요한 해석적 근사를 가정한 정리와, 그 근사 없이도 완료된 정리를 구분한다. 예를 들어 [두 블록의 결합](../Goldbach/Calibration.lean)에는 `baseMeanError`라는 가정이 보인다. 소스에 새 공리가 없어도 가정의 참이 확인됐다는 결론은 따라오지 않는다.

**리만 가설 관련 최근 공개 사례를 구분한다.** [Sutherland의 검증 기록](https://math.mit.edu/~drew/erh/)은 OpenAI가 공개한 데데킨트 제타함수 관련 증명의 특정 커밋에서 챌린지 파일과 비교한 결과를 보고한다. 기록에 따르면 Lean 4.34.1에서 관련 모듈 1,081개를 점검했다. 검증자가 명시하듯 공개한 형식 명제가 원래의 수학적 주장을 정확히 표현하는지는 별도 검토 대상이다. 우리 프로젝트는 그 증명에 의존하지 않는다. RH의 진위를 두 경우로 나눠 논증했고, Lean에서 RH를 결론으로 쓰는 정리에는 필요한 성장 조건을 명시했다. 이를 확인하려면 [독립 명제 파일](../Goldbach/CriticalStatements.lean), [한쪽 오차에서의 귀결](../Goldbach/CriticalBridges.lean), [양방향 동치](../Goldbach/VonKochBridges.lean)를 함께 읽으면 된다.

**연구 방향, 기술적 기여, 검증 범위를 구분한다.** [Wroński의 기여 설명](https://hexagonmath.org/pdf/2612.13167v1#page=38)은 목표 설정과 탐색 우선순위에 관한 연구자의 역할, 구체적인 추정과 증명 및 부분 Lean 형식화에 관한 ChatGPT와 Codex의 역할을 나누어 적는다. 이 저장소에서도 AI가 도운 범위를 기록했다. 예를 들어 [정리문](../Goldbach/JointStatements.lean)과 [벌점 곡선](../Goldbach/JointPrice.lean)은 직접 검사할 수 있고 논문의 무한 범위 추정에는 별도 검수가 필요하다.

## 4. 이번 결과의 평가

현재 우선순위가 높은 검토 대상은 [빈 열 수와 제타 영점](../papers/critical-columns.pdf)의 정리 1, 정리 2와 따름정리 3이다. 표본별 열 개수에서 체비쇼프 오차로 가는 연결과 제곱근 보정은 [직접 검사할 수 있는 명제](../Goldbach/CriticalStatements.lean)로 작성했다. 정리 4와 5의 진동, 자연밀도의 부재, 로그 극한분포에 대해서는 방법과 전제가 다른 별도의 전문가 검토가 필요하다. 검토 가치와 학술지 채택 가능성은 구별해야 한다.

다른 검토 후보는 **구간에서 약수합 계수를 복원하는 정리**와 **짧은 약수합으로 근사되고 유한한 수의 값만 취하는 소수 덮개의 반소수 질량 발산 정리**다. 문제의 정의가 짧고 독립적이며, 지필 원고와 별도 Lean 진술이 있다. 그다음은 반사된 두 약수합으로 쓸 수 있는 하한의 최적값과, 명시한 분포 검사를 통과하는 누락 모형이다. 이 두 방향은 해석적 추정의 균일성과 방법의 적용 범위가 핵심 검토 대상이다. 논문 심사나 최초성 판정을 받은 단계는 아니다.

강한 골드바흐로 되돌아가면 고정한 짝수에서 소수의 동시 출현을 보장하는 정보가 필요하다. 합성수 색 원고의 표에서 $B_*$는 소수를 덮는 집합 중 합성수 부분의 로그 가중치다. $T$와 $D$의 밀도 계수가 각각 $k$이고 여덟 추정의 각 오차가 $E$ 이하라면 다음 부등식이 충분하다.

$$
\mathcal C_I(B_*,B_*)> k(k-2)\mathfrak S(N)\lvert I\rvert+3E .
$$

표를 전개하면 왼쪽에서 기준항을 뺀 값은 구하려는 소수쌍의 로그 가중합과 $3E$ 이내로 일치한다. 기준항 자체가 크므로 합성수쌍을 많이 세는 것만으로는 남은 차이의 부호를 결정하지 못한다. 이 부등식은 열린 과제로 남아 있다.
