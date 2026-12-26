---
layout: default
title: Constants
permalink: /constants/
description: "Current lower and upper bounds on mathematical constants, such as Ramsey numbers, kissing numbers and cages, by family."
sidebar: family_nav.html
---

# Constants

{% include bracket_legend.html %}

{% include family_nav.html style="bar" %}

{% for category in site.data.categories %}
<hr>
<h2 class="text-center" id="msc-{{ category.msc }}">{{ category.msc }} {{ category.name }}</h2>

{% for family_id in category.families %}
{% assign family = site.data.families[family_id] %}
<h3 id="{{ family_id }}"><a href="{{ site.baseurl }}{{ family.page }}" class="text-decoration-none">{{ family.name }}</a></h3>

{% include family_image.html family=family %}

<p>{{ family.description }}</p>

{% include family_external_links.html family=family %}

{% include constant_tables/{{ family_id }}.html %}
<br>
{% endfor %}

{% endfor %}

<script defer src="{{ site.baseurl }}/assets/js/constant_cards.js"></script>
<script defer src="{{ site.baseurl }}/assets/js/family_nav.js"></script>
